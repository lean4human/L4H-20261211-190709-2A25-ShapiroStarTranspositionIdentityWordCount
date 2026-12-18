import Mathlib
import Target

private def Shapiro2A25.starProd {α : Type*} [DecidableEq α] (w : List α) :
    Equiv.Perm (Option α) :=
  (w.map fun a => Equiv.swap (none : Option α) (some a)).prod

private lemma Shapiro2A25.starProd_nil {α : Type*} [DecidableEq α] :
    Shapiro2A25.starProd ([] : List α) = 1 := rfl

private lemma Shapiro2A25.starProd_cons {α : Type*} [DecidableEq α] (a : α) (w : List α) :
    Shapiro2A25.starProd (a :: w) = Equiv.swap none (some a) * Shapiro2A25.starProd w := rfl

private lemma Shapiro2A25.starProd_append {α : Type*} [DecidableEq α] (u v : List α) :
    Shapiro2A25.starProd (u ++ v) = Shapiro2A25.starProd u * Shapiro2A25.starProd v := by
  simp [Shapiro2A25.starProd]

private lemma Shapiro2A25.starProd_apply_of_not_mem {α : Type*} [DecidableEq α]
    {w : List α} {a : α} (ha : a ∉ w) :
    Shapiro2A25.starProd w (some a) = some a := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    have hba : b ≠ a := fun h => ha (h ▸ List.mem_cons_self)
    have hat : a ∉ t := fun h => ha (List.mem_cons_of_mem b h)
    rw [Shapiro2A25.starProd_cons, Equiv.Perm.mul_apply, ih hat]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [Ne.symm hba])

private lemma Shapiro2A25.starProd_none_ne_of_not_mem {α : Type*} [DecidableEq α]
    {w : List α} {a : α} (ha : a ∉ w) :
    Shapiro2A25.starProd w none ≠ some a := by
  intro h
  have h1 := Shapiro2A25.starProd_apply_of_not_mem ha
  have h2 := (Shapiro2A25.starProd w).injective (h.trans h1.symm)
  exact absurd h2 (by simp)

private lemma Shapiro2A25.commute_swap_of_fix {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm (Option α)) (a : α)
    (h0 : σ none = none) (ha : σ (some a) = some a) :
    Equiv.swap none (some a) * σ * Equiv.swap none (some a) = σ := by
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply]
  by_cases hx0 : x = none
  · subst hx0
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right, h0, ha]
  · by_cases hxa : x = some a
    · subst hxa
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right, h0, ha]
    · rw [Equiv.swap_apply_of_ne_of_ne hx0 hxa]
      have hσ0 : σ x ≠ none := fun h => hx0 (σ.injective (h.trans h0.symm))
      have hσa : σ x ≠ some a := fun h => hxa (σ.injective (h.trans ha.symm))
      exact Equiv.swap_apply_of_ne_of_ne hσ0 hσa

private inductive Shapiro2A25.IsDyck {α : Type*} [DecidableEq α] :
    Finset α → List α → Prop where
  | nil : Shapiro2A25.IsDyck ∅ []
  | cons {a : α} {S₁ S₂ : Finset α} {m v : List α} :
      a ∉ S₁ → a ∉ S₂ → Disjoint S₁ S₂ →
      Shapiro2A25.IsDyck S₁ m → Shapiro2A25.IsDyck S₂ v →
      Shapiro2A25.IsDyck (insert a (S₁ ∪ S₂)) (a :: m ++ a :: v)

private lemma Shapiro2A25.IsDyck.starProd_eq_one {α : Type*} [DecidableEq α]
    {S : Finset α} {w : List α} (h : Shapiro2A25.IsDyck S w) :
    Shapiro2A25.starProd w = 1 := by
  induction h with
  | nil => rfl
  | @cons a S₁ S₂ m v _ _ _ _ _ ihm ihv =>
    rw [show a :: m ++ a :: v = [a] ++ m ++ [a] ++ v by simp,
        Shapiro2A25.starProd_append, Shapiro2A25.starProd_append, Shapiro2A25.starProd_append,
        ihm, ihv]
    simp [Shapiro2A25.starProd]

private lemma Shapiro2A25.IsDyck.length_eq {α : Type*} [DecidableEq α]
    {S : Finset α} {w : List α} (h : Shapiro2A25.IsDyck S w) :
    w.length = 2 * S.card := by
  induction h with
  | nil => simp
  | @cons a S₁ S₂ m v ha1 ha2 hdisj _ _ ihm ihv =>
    have haU : a ∉ S₁ ∪ S₂ := by simp [ha1, ha2]
    rw [Finset.card_insert_of_notMem haU, Finset.card_union_of_disjoint hdisj]
    simp only [List.length_cons, List.length_append, ihm, ihv]
    omega

private lemma Shapiro2A25.IsDyck.toFinset_eq {α : Type*} [DecidableEq α]
    {S : Finset α} {w : List α} (h : Shapiro2A25.IsDyck S w) :
    w.toFinset = S := by
  induction h with
  | nil => simp
  | cons _ _ _ _ _ ihm ihv =>
    simp only [List.toFinset_cons, List.toFinset_append, ihm, ihv]
    ext x
    simp only [Finset.mem_insert, Finset.mem_union]
    tauto

private lemma Shapiro2A25.IsDyck.not_mem {α : Type*} [DecidableEq α]
    {S : Finset α} {w : List α} (h : Shapiro2A25.IsDyck S w) {x : α} (hx : x ∉ S) :
    x ∉ w := by
  intro hmem
  exact hx (h.toFinset_eq ▸ List.mem_toFinset.mpr hmem)

private lemma Shapiro2A25.IsDyck.split {α : Type*} [DecidableEq α]
    {T : Finset α} {w : List α} (h : Shapiro2A25.IsDyck T w) :
    ∀ {m v : List α}, w = m ++ v → Shapiro2A25.starProd m none = none →
      ∃ S₁ S₂ : Finset α, Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = T ∧
        Shapiro2A25.IsDyck S₁ m ∧ Shapiro2A25.IsDyck S₂ v := by
  induction h with
  | nil =>
    intro m v hmv _
    have hm : m = [] := (List.append_eq_nil_iff.mp hmv.symm).1
    have hv : v = [] := (List.append_eq_nil_iff.mp hmv.symm).2
    subst hm; subst hv
    exact ⟨∅, ∅, Finset.disjoint_empty_left _, by simp, .nil, .nil⟩
  | @cons b S₁₀ S₂₀ m₀ v₀ hb1 hb2 hdisj hm₀ hv₀ _ ihv =>
    intro m v hmv hfix
    cases m with
    | nil =>
      simp only [List.nil_append] at hmv
      subst hmv
      exact ⟨∅, insert b (S₁₀ ∪ S₂₀), Finset.disjoint_empty_left _, by simp, .nil,
        .cons hb1 hb2 hdisj hm₀ hv₀⟩
    | cons c m' =>
      simp only [List.cons_append] at hmv
      have hcb : b = c := (List.cons.inj hmv).1
      have htail : m₀ ++ b :: v₀ = m' ++ v := (List.cons.inj hmv).2
      subst hcb
      have hb_not_m₀ : b ∉ m₀ := hm₀.not_mem hb1
      have hb_not_v₀ : b ∉ v₀ := hv₀.not_mem hb2
      -- Compare lengths of m' and m₀
      by_cases hlen : m'.length ≤ m₀.length
      · -- m' is a prefix of m₀, so b ∉ m'
        have hpref : ∃ r, m₀ = m' ++ r := by
          have h1 := congr_arg (List.take m'.length) htail
          rw [List.take_append_of_le_length hlen, List.take_left] at h1
          have htake := List.take_append_drop m'.length m₀
          rw [h1] at htake
          exact ⟨m₀.drop m'.length, htake.symm⟩
        rcases hpref with ⟨r, hr⟩
        have hb_not_m' : b ∉ m' := fun h => hb_not_m₀ (hr ▸ List.mem_append_left r h)
        rw [Shapiro2A25.starProd_cons, Equiv.Perm.mul_apply] at hfix
        have h1 : Shapiro2A25.starProd m' none = some b := by
          have := congr_arg (Equiv.swap (none : Option α) (some b)) hfix
          simpa [Equiv.swap_apply_left] using this
        exact absurd h1 (Shapiro2A25.starProd_none_ne_of_not_mem hb_not_m')
      · -- m₀.length < m'.length, so m' = m₀ ++ b :: m₁ and v₀ = m₁ ++ v
        have hlt : m₀.length < m'.length := Nat.lt_of_not_ge hlen
        have htake : m'.take m₀.length = m₀ := by
          have h1 := congr_arg (List.take m₀.length) htail
          rw [List.take_left, List.take_append_of_le_length (le_of_lt hlt)] at h1
          exact h1.symm
        have hdrop : b :: v₀ = m'.drop m₀.length ++ v := by
          have h1 := congr_arg (List.drop m₀.length) htail
          rw [List.drop_left, List.drop_append_of_le_length (le_of_lt hlt)] at h1
          exact h1
        cases hd : m'.drop m₀.length with
        | nil =>
          have : m'.length ≤ m₀.length := List.drop_eq_nil_iff.mp hd
          omega
        | cons d m₁ =>
          rw [hd, List.cons_append] at hdrop
          have hdb : b = d := (List.cons.inj hdrop).1
          have hv₀_eq : v₀ = m₁ ++ v := (List.cons.inj hdrop).2
          subst hdb
          have hm'_eq : m' = m₀ ++ b :: m₁ := by
            rw [← List.take_append_drop m₀.length m', htake, hd]
          have hfix1 : Shapiro2A25.starProd m₁ none = none := by
            rw [hm'_eq, show b :: (m₀ ++ b :: m₁) = ([b] ++ m₀ ++ [b]) ++ m₁ by simp,
                Shapiro2A25.starProd_append, Shapiro2A25.starProd_append, Shapiro2A25.starProd_append,
                hm₀.starProd_eq_one] at hfix
            simpa [Shapiro2A25.starProd] using hfix
          obtain ⟨T₁, T₂, hTdisj, hTunion, hTm₁, hTv⟩ := ihv hv₀_eq hfix1
          have hbT1 : b ∉ T₁ := fun h => hb2 (hTunion ▸ Finset.mem_union_left T₂ h)
          have hdisj1 : Disjoint S₁₀ T₁ :=
            Disjoint.mono_right (hTunion ▸ Finset.subset_union_left) hdisj
          have hdisj_all : Disjoint (insert b (S₁₀ ∪ T₁)) T₂ := by
            rw [Finset.disjoint_insert_left]
            refine ⟨fun h => hb2 (hTunion ▸ Finset.mem_union_right T₁ h), ?_⟩
            rw [Finset.disjoint_union_left]
            exact ⟨Disjoint.mono_right (hTunion ▸ Finset.subset_union_right) hdisj, hTdisj⟩
          have hunion_all : insert b (S₁₀ ∪ T₁) ∪ T₂ = insert b (S₁₀ ∪ S₂₀) := by
            rw [Finset.insert_union, Finset.union_assoc, hTunion]
          refine ⟨insert b (S₁₀ ∪ T₁), T₂, hdisj_all, hunion_all, ?_, hTv⟩
          rw [hm'_eq]
          exact .cons hb1 hbT1 hdisj1 hm₀ hTm₁

private lemma Shapiro2A25.sum_count_toFinset {α : Type*} [DecidableEq α] (l : List α) :
    ∑ x ∈ l.toFinset, l.count x = l.length := by
  induction l with
  | nil => simp
  | cons b t iht =>
    by_cases hb : b ∈ t
    · have htf : (b :: t).toFinset = t.toFinset := by
        ext y; simp only [List.mem_toFinset, List.mem_cons]
        exact ⟨fun h => h.elim (fun h => h ▸ hb) id, Or.inr⟩
      rw [htf]
      have h1 : ∑ x ∈ t.toFinset, (b :: t).count x =
          ∑ x ∈ t.toFinset, (t.count x + if b = x then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [List.count_cons]
        by_cases hbx : b = x
        · subst hbx; simp
        · simp [hbx]
      rw [h1, Finset.sum_add_distrib, iht]
      simp [List.mem_toFinset.mpr hb]
    · have htf : (b :: t).toFinset = insert b t.toFinset := by simp
      rw [htf, Finset.sum_insert (by simp [hb])]
      have h1 : (b :: t).count b = 1 := by
        rw [List.count_cons_self, List.count_eq_zero.mpr hb]
      have h2 : ∑ x ∈ t.toFinset, (b :: t).count x = ∑ x ∈ t.toFinset, t.count x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxb : x ≠ b := fun h => hb (h ▸ List.mem_toFinset.mp hx)
        rw [List.count_cons_of_ne (Ne.symm hxb)]
      rw [h1, h2, iht]; simp; omega

private lemma Shapiro2A25.isDyck_of_starProd_eq_one {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ (S : Finset α) (w : List α),
      S.card = n → w.length = 2 * n → w.toFinset = S → Shapiro2A25.starProd w = 1 →
      Shapiro2A25.IsDyck S w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S w hcard hlen hfin hprod
    cases n with
    | zero =>
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      have hw : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hS; subst hw
      exact .nil
    | succ m =>
      -- Every element in S appears at least twice in w
      have hcount_ge2 : ∀ x ∈ S, 2 ≤ w.count x := by
        intro x hx
        have hxmem : x ∈ w := List.mem_toFinset.mp (hfin.symm ▸ hx)
        have hpos : 1 ≤ w.count x := List.count_pos_iff.mpr hxmem
        by_contra hlt
        have h1 : w.count x = 1 := by omega
        obtain ⟨u, v, huv⟩ := List.append_of_mem hxmem
        have hcnt : w.count x = u.count x + 1 + v.count x := by
          rw [huv, List.count_append, List.count_cons_self]
          omega
        have hxu' : x ∉ u := List.count_eq_zero.mp (by omega)
        have hxv' : x ∉ v := List.count_eq_zero.mp (by omega)
        have hfx := congr_arg (fun σ : Equiv.Perm (Option α) => σ (some x)) hprod
        rw [huv, Shapiro2A25.starProd_append, Shapiro2A25.starProd_cons,
            Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Shapiro2A25.starProd_apply_of_not_mem hxv',
            Equiv.swap_apply_right, Equiv.Perm.one_apply] at hfx
        exact Shapiro2A25.starProd_none_ne_of_not_mem hxu' hfx
      -- Sum of counts over S equals w.length = 2 * (m + 1)
      have hsum_count : ∑ x ∈ S, w.count x = w.length := by
        rw [← hfin]; exact Shapiro2A25.sum_count_toFinset w
      have hcount_eq2 : ∀ x ∈ S, w.count x = 2 := by
        have hsum_ge : ∑ x ∈ S, 2 ≤ ∑ x ∈ S, w.count x :=
          Finset.sum_le_sum fun x hx => hcount_ge2 x hx
        have hsum_eq : ∑ x ∈ S, 2 = ∑ x ∈ S, w.count x := by
          rw [Finset.sum_const, smul_eq_mul, hcard, hsum_count, hlen]; ring
        intro x hx
        by_contra hne
        have hgt : 2 < w.count x := by have := hcount_ge2 x hx; omega
        have hstrict : ∑ y ∈ S, 2 < ∑ y ∈ S, w.count y :=
          Finset.sum_lt_sum (fun y hy => hcount_ge2 y hy) ⟨x, hx, hgt⟩
        omega
      cases w with
      | nil => simp at hlen
      | cons a rest =>
        have haS : a ∈ S := hfin ▸ List.mem_toFinset.mpr List.mem_cons_self
        have ha_rest_cnt : rest.count a = 1 := by
          have := hcount_eq2 a haS
          rw [List.count_cons_self] at this
          omega
        have ha_rest : a ∈ rest := List.count_pos_iff.mp (by omega)
        obtain ⟨mid, tail, hrest⟩ := List.append_of_mem ha_rest
        have hcnt_a : rest.count a = mid.count a + 1 + tail.count a := by
          rw [hrest, List.count_append, List.count_cons_self]; omega
        have ha_mid : a ∉ mid := List.count_eq_zero.mp (by omega)
        have ha_tail : a ∉ tail := List.count_eq_zero.mp (by omega)
        -- Prove starProd mid none = none
        have hmid_none : Shapiro2A25.starProd mid none = none := by
          have hfx := congr_arg (fun σ : Equiv.Perm (Option α) => σ (some a)) hprod
          rw [hrest, show a :: (mid ++ a :: tail) = [a] ++ mid ++ [a] ++ tail by simp,
              Shapiro2A25.starProd_append, Shapiro2A25.starProd_append, Shapiro2A25.starProd_append,
              Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              Shapiro2A25.starProd_apply_of_not_mem ha_tail] at hfx
          have hsingle : Shapiro2A25.starProd [a] = Equiv.swap none (some a) := by
            simp [Shapiro2A25.starProd]
          rw [hsingle, Equiv.swap_apply_right, Equiv.Perm.one_apply] at hfx
          have := congr_arg (Equiv.swap (none : Option α) (some a)) hfx
          simpa [Equiv.swap_apply_right] using this
        have hprod' : Shapiro2A25.starProd (mid ++ tail) = 1 := by
          have hcomm := Shapiro2A25.commute_swap_of_fix (Shapiro2A25.starProd mid) a
            hmid_none (Shapiro2A25.starProd_apply_of_not_mem ha_mid)
          have hsingle : Shapiro2A25.starProd [a] = Equiv.swap none (some a) := by
            simp [Shapiro2A25.starProd]
          rw [hrest, show a :: (mid ++ a :: tail) = [a] ++ mid ++ [a] ++ tail by simp,
              Shapiro2A25.starProd_append, Shapiro2A25.starProd_append,
              Shapiro2A25.starProd_append, hsingle, hcomm] at hprod
          rwa [Shapiro2A25.starProd_append]
        have hcard' : (S.erase a).card = m := by
          rw [Finset.card_erase_of_mem haS, hcard]; omega
        have hlen' : (mid ++ tail).length = 2 * m := by
          rw [hrest] at hlen
          simp only [List.length_cons, List.length_append] at hlen ⊢
          omega
        have hfin' : (mid ++ tail).toFinset = S.erase a := by
          ext x
          simp only [List.mem_toFinset, List.mem_append, Finset.mem_erase]
          constructor
          · intro hx
            have hxa : x ≠ a := fun h => by
              subst h; exact hx.elim ha_mid ha_tail
            refine ⟨hxa, ?_⟩
            rw [← hfin, List.mem_toFinset, hrest]
            exact List.mem_cons_of_mem a (hx.elim (fun h => List.mem_append_left _ h)
              (fun h => List.mem_append_right _ (List.mem_cons_of_mem a h)))
          · rintro ⟨hxa, hxS⟩
            rw [← hfin, List.mem_toFinset, hrest] at hxS
            rcases List.mem_cons.mp hxS with rfl | hx1
            · exact absurd rfl hxa
            · rcases List.mem_append.mp hx1 with h1 | h2
              · exact Or.inl h1
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact absurd rfl hxa
                · exact Or.inr h3
        have hdyck' : Shapiro2A25.IsDyck (S.erase a) (mid ++ tail) :=
          ih m (Nat.lt_succ_self m) (S.erase a) (mid ++ tail) hcard' hlen' hfin' hprod'
        obtain ⟨S₁, S₂, hdisj, hunion, hS₁, hS₂⟩ := hdyck'.split rfl hmid_none
        have ha1 : a ∉ S₁ := fun h => (Finset.notMem_erase a S) (hunion ▸ Finset.mem_union_left S₂ h)
        have ha2 : a ∉ S₂ := fun h => (Finset.notMem_erase a S) (hunion ▸ Finset.mem_union_right S₁ h)
        have hSeq : insert a (S₁ ∪ S₂) = S := by
          rw [hunion, Finset.insert_erase haS]
        rw [← hSeq, hrest]
        exact .cons ha1 ha2 hdisj hS₁ hS₂


private def Shapiro2A25.dyckWordsN {α : Type*} [DecidableEq α] :
    ℕ → Finset α → Finset (List α)
  | 0, _ => {[]}
  | n + 1, S =>
    S.biUnion fun a =>
      (Finset.range (n + 1)).biUnion fun k =>
        if _ : k ≤ n then
          ((S.erase a).powersetCard k).biUnion fun S₁ =>
            (Shapiro2A25.dyckWordsN k S₁).biUnion fun m =>
              (Shapiro2A25.dyckWordsN (n - k) ((S.erase a) \ S₁)).image fun v =>
                a :: m ++ a :: v
        else ∅
termination_by n => n
decreasing_by all_goals omega

private lemma Shapiro2A25.mem_dyckWordsN_iff {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ (S : Finset α) (w : List α), S.card = n →
      (w ∈ Shapiro2A25.dyckWordsN n S ↔ Shapiro2A25.IsDyck S w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S w hcard
    cases n with
    | zero =>
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      rw [Shapiro2A25.dyckWordsN]
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; exact .nil
      · intro h
        have hlen := h.length_eq
        simp at hlen
        exact hlen
    | succ m =>
      rw [Shapiro2A25.dyckWordsN]
      have hsimp_if : ∀ a ∈ S,
          ((Finset.range (m + 1)).biUnion fun k =>
            if _ : k ≤ m then
              ((S.erase a).powersetCard k).biUnion fun S₁ =>
                (Shapiro2A25.dyckWordsN k S₁).biUnion fun mid =>
                  (Shapiro2A25.dyckWordsN (m - k) ((S.erase a) \ S₁)).image fun v =>
                    a :: mid ++ a :: v
            else ∅) =
          (Finset.range (m + 1)).biUnion fun k =>
            ((S.erase a).powersetCard k).biUnion fun S₁ =>
              (Shapiro2A25.dyckWordsN k S₁).biUnion fun mid =>
                (Shapiro2A25.dyckWordsN (m - k) ((S.erase a) \ S₁)).image fun v =>
                  a :: mid ++ a :: v := by
        intro a _
        apply Finset.biUnion_congr rfl
        intro k hk
        rw [dite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [Finset.biUnion_congr rfl hsimp_if]
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨a, haS, k, hk, S₁, ⟨hS₁sub, hS₁card⟩, mid, hmid, v, hv, rfl⟩
        have hS₂card : ((S.erase a) \ S₁).card = m - k := by
          rw [Finset.card_sdiff_of_subset hS₁sub, Finset.card_erase_of_mem haS, hcard, hS₁card]
          omega
        have hdm : Shapiro2A25.IsDyck S₁ mid :=
          (ih k hk S₁ mid hS₁card).mp hmid
        have hdv : Shapiro2A25.IsDyck ((S.erase a) \ S₁) v :=
          (ih (m - k) (by omega) ((S.erase a) \ S₁) v hS₂card).mp hv
        have ha1 : a ∉ S₁ := fun h => (Finset.notMem_erase a S) (hS₁sub h)
        have ha2 : a ∉ (S.erase a) \ S₁ := fun h =>
          (Finset.notMem_erase a S) (Finset.sdiff_subset h)
        have hdisj : Disjoint S₁ ((S.erase a) \ S₁) := Finset.disjoint_sdiff
        have hSeq : insert a (S₁ ∪ ((S.erase a) \ S₁)) = S := by
          rw [Finset.union_sdiff_of_subset hS₁sub, Finset.insert_erase haS]
        rw [← hSeq]
        exact .cons ha1 ha2 hdisj hdm hdv
      · intro h
        cases h with
        | nil => simp at hcard
        | @cons a S₁ S₂ mid v ha1 ha2 hdisj hdm hdv =>
          have haU : a ∉ S₁ ∪ S₂ := by simp [ha1, ha2]
          have hcardU : S₁.card + S₂.card = m := by
            rw [Finset.card_insert_of_notMem haU, Finset.card_union_of_disjoint hdisj] at hcard
            omega
          have haS : a ∈ insert a (S₁ ∪ S₂) := Finset.mem_insert_self a _
          have herase : (insert a (S₁ ∪ S₂)).erase a = S₁ ∪ S₂ := Finset.erase_insert haU
          have hS₁sub : S₁ ⊆ (insert a (S₁ ∪ S₂)).erase a := by
            rw [herase]; exact Finset.subset_union_left
          have hsdiff : (insert a (S₁ ∪ S₂)).erase a \ S₁ = S₂ := by
            rw [herase, Finset.union_sdiff_cancel_left hdisj]
          refine ⟨a, haS, S₁.card, by omega, S₁, ⟨hS₁sub, rfl⟩, mid, ?_, v, ?_, rfl⟩
          · exact (ih S₁.card (by omega) S₁ mid rfl).mpr hdm
          · rw [hsdiff]
            exact (ih (m - S₁.card) (by omega) S₂ v (by omega)).mpr hdv

private lemma Shapiro2A25.card_dyckWordsN {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ S : Finset α, S.card = n →
      (Shapiro2A25.dyckWordsN n S).card = catalan n * n.factorial := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard
    cases n with
    | zero =>
      rw [Shapiro2A25.dyckWordsN, catalan_zero]
      simp
    | succ m =>
      rw [Shapiro2A25.dyckWordsN]
      have hsimp_if : ∀ a ∈ S,
          ((Finset.range (m + 1)).biUnion fun k =>
            if _ : k ≤ m then
              ((S.erase a).powersetCard k).biUnion fun S₁ =>
                (Shapiro2A25.dyckWordsN k S₁).biUnion fun mid =>
                  (Shapiro2A25.dyckWordsN (m - k) ((S.erase a) \ S₁)).image fun v =>
                    a :: mid ++ a :: v
            else ∅) =
          (Finset.range (m + 1)).biUnion fun k =>
            ((S.erase a).powersetCard k).biUnion fun S₁ =>
              (Shapiro2A25.dyckWordsN k S₁).biUnion fun mid =>
                (Shapiro2A25.dyckWordsN (m - k) ((S.erase a) \ S₁)).image fun v =>
                  a :: mid ++ a :: v := by
        intro a _
        apply Finset.biUnion_congr rfl
        intro k hk
        rw [dite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [Finset.biUnion_congr rfl hsimp_if]
      have hcard_inner : ∀ a ∈ S,
          ((Finset.range (m + 1)).biUnion fun k =>
            ((S.erase a).powersetCard k).biUnion fun S₁ =>
              (Shapiro2A25.dyckWordsN k S₁).biUnion fun mid =>
                (Shapiro2A25.dyckWordsN (m - k) ((S.erase a) \ S₁)).image fun v =>
                  a :: mid ++ a :: v).card =
            catalan (m + 1) * m.factorial := by
        intro a haS
        rw [Finset.card_biUnion]
        · have hsum_k : ∀ k ∈ Finset.range (m + 1),
              (((S.erase a).powersetCard k).biUnion fun S₁ =>
                (Shapiro2A25.dyckWordsN k S₁).biUnion fun mid =>
                  (Shapiro2A25.dyckWordsN (m - k) ((S.erase a) \ S₁)).image fun v =>
                    a :: mid ++ a :: v).card =
                m.factorial * (catalan k * catalan (m - k)) := by
            intro k hk
            have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [Finset.card_biUnion]
            · have hsum_S₁ : ∀ S₁ ∈ (S.erase a).powersetCard k,
                  ((Shapiro2A25.dyckWordsN k S₁).biUnion fun mid =>
                    (Shapiro2A25.dyckWordsN (m - k) ((S.erase a) \ S₁)).image fun v =>
                      a :: mid ++ a :: v).card =
                    (catalan k * k.factorial) * (catalan (m - k) * (m - k).factorial) := by
                intro S₁ hS₁
                obtain ⟨hS₁sub, hS₁card⟩ := Finset.mem_powersetCard.mp hS₁
                have hS₂card : ((S.erase a) \ S₁).card = m - k := by
                  rw [Finset.card_sdiff_of_subset hS₁sub, Finset.card_erase_of_mem haS, hcard, hS₁card]
                  omega
                rw [Finset.card_biUnion]
                · have hsum_mid : ∀ mid ∈ Shapiro2A25.dyckWordsN k S₁,
                      ((Shapiro2A25.dyckWordsN (m - k) ((S.erase a) \ S₁)).image fun v =>
                        a :: mid ++ a :: v).card =
                        catalan (m - k) * (m - k).factorial := by
                    intro mid _
                    rw [Finset.card_image_of_injective]
                    · exact ih (m - k) (by omega) ((S.erase a) \ S₁) hS₂card
                    · intro v₁ v₂ hv
                      have := (List.cons.inj hv).2
                      exact (List.cons.inj (List.append_cancel_left this)).2
                  rw [Finset.sum_congr rfl hsum_mid, Finset.sum_const, smul_eq_mul,
                      ih k (by omega) S₁ hS₁card]
                · intro mid₁ hmid₁ mid₂ hmid₂ hne
                  rw [Function.onFun, Finset.disjoint_left]
                  intro w hw1 hw2
                  rcases Finset.mem_image.mp hw1 with ⟨v₁, _, rfl⟩
                  rcases Finset.mem_image.mp hw2 with ⟨v₂, _, heq⟩
                  have h1 : mid₁ ++ a :: v₁ = mid₂ ++ a :: v₂ := (List.cons.inj heq).2.symm
                  have hdm1 : Shapiro2A25.IsDyck S₁ mid₁ :=
                    (Shapiro2A25.mem_dyckWordsN_iff k S₁ mid₁ hS₁card).mp hmid₁
                  have hdm2 : Shapiro2A25.IsDyck S₁ mid₂ :=
                    (Shapiro2A25.mem_dyckWordsN_iff k S₁ mid₂ hS₁card).mp hmid₂
                  have hlen_eq : mid₁.length = mid₂.length := by
                    rw [hdm1.length_eq, hdm2.length_eq]
                  exact hne (List.append_inj h1 hlen_eq).1
              rw [Finset.sum_congr rfl hsum_S₁, Finset.sum_const, smul_eq_mul,
                  Finset.card_powersetCard, Finset.card_erase_of_mem haS, hcard,
                  Nat.add_sub_cancel]
              have hch : m.choose k * k.factorial * (m - k).factorial = m.factorial :=
                Nat.choose_mul_factorial_mul_factorial hk'
              calc m.choose k * ((catalan k * k.factorial) * (catalan (m - k) * (m - k).factorial))
                  = (m.choose k * k.factorial * (m - k).factorial) * (catalan k * catalan (m - k)) := by ring
                _ = m.factorial * (catalan k * catalan (m - k)) := by rw [hch]
            · intro S₁ hS₁ S₁' hS₁' hne
              rw [Function.onFun, Finset.disjoint_left]
              intro w hw1 hw2
              simp only [Finset.mem_biUnion, Finset.mem_image] at hw1 hw2
              rcases hw1 with ⟨mid₁, hmid₁, v₁, _, rfl⟩
              rcases hw2 with ⟨mid₂, hmid₂, v₂, _, heq⟩
              have h1 : mid₁ ++ a :: v₁ = mid₂ ++ a :: v₂ := (List.cons.inj heq).2.symm
              obtain ⟨_, hS₁card⟩ := Finset.mem_powersetCard.mp hS₁
              obtain ⟨_, hS₁'card⟩ := Finset.mem_powersetCard.mp hS₁'
              have hdm1 : Shapiro2A25.IsDyck S₁ mid₁ :=
                (Shapiro2A25.mem_dyckWordsN_iff k S₁ mid₁ hS₁card).mp hmid₁
              have hdm2 : Shapiro2A25.IsDyck S₁' mid₂ :=
                (Shapiro2A25.mem_dyckWordsN_iff k S₁' mid₂ hS₁'card).mp hmid₂
              have hlen_eq : mid₁.length = mid₂.length := by
                rw [hdm1.length_eq, hdm2.length_eq, hS₁card, hS₁'card]
              have hmid_eq : mid₁ = mid₂ := (List.append_inj h1 hlen_eq).1
              have hS_eq : S₁ = S₁' := by
                rw [← hdm1.toFinset_eq, ← hdm2.toFinset_eq, hmid_eq]
              exact hne hS_eq
          rw [Finset.sum_congr rfl hsum_k, ← Finset.mul_sum]
          have hcat : catalan (m + 1) = ∑ k ∈ Finset.range (m + 1), catalan k * catalan (m - k) := by
            rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun k => catalan k * catalan (m - k)) (m + 1)]
          rw [← hcat, mul_comm]
        · intro k₁ hk₁ k₂ hk₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro w hw1 hw2
          simp only [Finset.mem_biUnion, Finset.mem_image] at hw1 hw2
          rcases hw1 with ⟨S₁, hS₁, mid₁, hmid₁, v₁, _, rfl⟩
          rcases hw2 with ⟨S₁', hS₁', mid₂, hmid₂, v₂, _, heq⟩
          have h1 : mid₁ ++ a :: v₁ = mid₂ ++ a :: v₂ := (List.cons.inj heq).2.symm
          obtain ⟨hS₁sub, hS₁card⟩ := Finset.mem_powersetCard.mp hS₁
          obtain ⟨hS₁'sub, hS₁'card⟩ := Finset.mem_powersetCard.mp hS₁'
          have hdm1 : Shapiro2A25.IsDyck S₁ mid₁ :=
            (Shapiro2A25.mem_dyckWordsN_iff k₁ S₁ mid₁ hS₁card).mp hmid₁
          have hdm2 : Shapiro2A25.IsDyck S₁' mid₂ :=
            (Shapiro2A25.mem_dyckWordsN_iff k₂ S₁' mid₂ hS₁'card).mp hmid₂
          have ha1 : a ∉ mid₁ := hdm1.not_mem (fun h => (Finset.notMem_erase a S) (hS₁sub h))
          have ha2 : a ∉ mid₂ := hdm2.not_mem (fun h => (Finset.notMem_erase a S) (hS₁'sub h))
          have hlen_eq : mid₁.length = mid₂.length := by
            by_contra hlt
            rcases lt_or_gt_of_ne hlt with h | h
            · have ha_in : a ∈ mid₂ := by
                have hget := congr_arg (fun l : List α => l[mid₁.length]?) h1
                simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, List.getElem?_append_left h] at hget
                exact List.mem_of_getElem? hget.symm
              exact ha2 ha_in
            · have ha_in : a ∈ mid₁ := by
                have hget := congr_arg (fun l : List α => l[mid₂.length]?) h1
                simp only [List.getElem?_append_left h,
                  List.getElem?_append_right (le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero] at hget
                exact List.mem_of_getElem? hget
              exact ha1 ha_in
          rw [hdm1.length_eq, hdm2.length_eq, hS₁card, hS₁'card] at hlen_eq
          exact hne (by omega)
      rw [Finset.card_biUnion]
      · rw [Finset.sum_congr rfl hcard_inner, Finset.sum_const, smul_eq_mul, hcard,
            Nat.factorial_succ]
        ring
      · intro a₁ _ a₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_biUnion, Finset.mem_image] at hw1 hw2
        rcases hw1 with ⟨_, _, _, _, _, _, _, _, rfl⟩
        rcases hw2 with ⟨_, _, _, _, _, _, _, _, heq⟩
        exact hne (List.cons.inj heq).1.symm

theorem wishpool_solution : wishpool_target_prop := by
  intro e _
  let identityWords := (Finset.univ : Finset (Fin (2 * e) → Fin e)).filter fun w =>
    Finset.univ.image w = (Finset.univ : Finset (Fin e)) ∧
      (List.ofFn (fun i : Fin (2 * e) =>
        Equiv.swap (none : Option (Fin e)) (some (w i)))).prod = 1
  have himage : identityWords.image List.ofFn =
      Shapiro2A25.dyckWordsN e (Finset.univ : Finset (Fin e)) := by
    ext l
    rw [Finset.mem_image, Shapiro2A25.mem_dyckWordsN_iff e Finset.univ l (by simp)]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simp only [identityWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      apply Shapiro2A25.isDyck_of_starProd_eq_one e Finset.univ (List.ofFn w) (by simp)
      · simp
      · ext x
        simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_univ, iff_true]
        have hx : x ∈ Finset.univ.image w := hw.1.symm ▸ Finset.mem_univ x
        rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      · simpa [Shapiro2A25.starProd, List.map_ofFn, Function.comp_def] using hw.2
    · intro hdyck
      have hlen : l.length = 2 * e := by simpa using hdyck.length_eq
      refine ⟨fun i : Fin (2 * e) => l.get ⟨i.val, by omega⟩, ?_, ?_⟩
      · simp only [identityWords, Finset.mem_filter, Finset.mem_univ, true_and]
        have hofFn : List.ofFn (fun i : Fin (2 * e) => l.get ⟨i.val, by omega⟩) = l := by
          apply List.ext_getElem
          · simp [hlen]
          · intro i hi1 hi2; simp
        refine ⟨?_, ?_⟩
        · ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          have hx : x ∈ l := List.mem_toFinset.mp (hdyck.toFinset_eq.symm ▸ Finset.mem_univ x)
          rcases List.mem_iff_get.mp hx with ⟨j, hj⟩
          exact ⟨⟨j.val, by omega⟩, hj⟩
        · have h1 := hdyck.starProd_eq_one
          rw [← hofFn] at h1
          simpa [Shapiro2A25.starProd, List.map_ofFn, Function.comp_def] using h1
      · apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 hi2; simp
  have hcard : identityWords.card = catalan e * e.factorial := by
    have hinj : Function.Injective (List.ofFn : (Fin (2 * e) → Fin e) → List (Fin e)) :=
      List.ofFn_injective
    rw [← Finset.card_image_of_injective identityWords hinj, himage]
    exact Shapiro2A25.card_dyckWordsN e Finset.univ (by simp)
  change identityWords.card * (e + 1).factorial = (2 * e).factorial
  rw [hcard]
  have hcat : (e + 1) * catalan e = Nat.centralBinom e := by
    have h1 := catalan_eq_centralBinom_div e
    have h2 : e + 1 ∣ Nat.centralBinom e := Nat.succ_dvd_centralBinom e
    rw [h1]
    exact Nat.mul_div_cancel' h2
  have hcb : Nat.centralBinom e * e.factorial * e.factorial = (2 * e).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (show e ≤ 2 * e by omega)
    simpa [show 2 * e - e = e by omega] using this
  calc catalan e * e.factorial * (e + 1).factorial
      = catalan e * e.factorial * ((e + 1) * e.factorial) := by rw [Nat.factorial_succ]
    _ = ((e + 1) * catalan e) * e.factorial * e.factorial := by ring
    _ = Nat.centralBinom e * e.factorial * e.factorial := by rw [hcat]
    _ = (2 * e).factorial := hcb

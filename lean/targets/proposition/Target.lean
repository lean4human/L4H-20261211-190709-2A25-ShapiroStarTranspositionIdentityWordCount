import Mathlib

def wishpool_target_prop : Prop :=
  ∀ e : ℕ, 0 < e →
    let identityWords := (Finset.univ : Finset (Fin (2 * e) → Fin e)).filter fun w =>
      Finset.univ.image w = (Finset.univ : Finset (Fin e)) ∧
        (List.ofFn (fun i : Fin (2 * e) =>
          Equiv.swap (none : Option (Fin e)) (some (w i)))).prod = 1
    identityWords.card * Nat.factorial (e + 1) = Nat.factorial (2 * e)

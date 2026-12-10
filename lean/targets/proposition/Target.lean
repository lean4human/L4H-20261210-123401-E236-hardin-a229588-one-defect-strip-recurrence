import Mathlib

abbrev HardinA229588.Column (q k : ℕ) := Fin k → Fin q

def HardinA229588.bondDefects {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : HardinA229588.Column q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def HardinA229588.tailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    HardinA229588.Column q k → List (HardinA229588.Column q k) → ℕ
  | _, [] => 0
  | r, t :: ts => HardinA229588.bondDefects V r t + HardinA229588.bondDefects H t t +
      HardinA229588.tailDefects H V t ts

def HardinA229588.defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (HardinA229588.Column q k) → ℕ
  | [] => 0
  | r :: rs => HardinA229588.bondDefects H r r + HardinA229588.tailDefects H V r rs

def HardinA229588.withinColumn : Finset (Fin 3 × Fin 3) := ∅

/-- Pairs of row indices in successive columns, left column first. -/
def HardinA229588.betweenColumns : Finset (Fin 3 × Fin 3) :=
  {(0, 0), (1, 1), (2, 2), (1, 0), (2, 1)}

def HardinA229588.canonical {C : Type*} [LT C] {q : ℕ} (A : C → Fin q) : Prop :=
  ∀ i b, b < A i → ∃ j, j < i ∧ A j = b

/-- Exactly one monochromatic bond, with colors introduced in row-major order. -/
noncomputable def HardinA229588.count (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun A : Fin 3 × Fin n → Fin 3 =>
    HardinA229588.defects HardinA229588.withinColumn HardinA229588.betweenColumns
      (List.ofFn fun j i => A (i, j)) = 1 ∧
    @HardinA229588.canonical (Fin 3 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A).card

/-- OEIS A229588, empirical recurrence at every column index at least seven. -/
def wishpool_target_prop : Prop :=
  ∀ t : ℕ,
    (HardinA229588.count (t + 7) : ℤ) =
      10 * (HardinA229588.count (t + 6) : ℤ) - 29 * (HardinA229588.count (t + 5) : ℤ) +
      20 * (HardinA229588.count (t + 4) : ℤ) - 4 * (HardinA229588.count (t + 3) : ℤ)

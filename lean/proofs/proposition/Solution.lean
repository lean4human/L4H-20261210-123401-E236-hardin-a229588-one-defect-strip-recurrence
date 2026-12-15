-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229588Strip

/-! Bridge the archived target to the Trureturing proof at
5f1bb01d92f79c036c93b564d2a7931573620ef4. -/

open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical (Canonical)

private theorem hardinA229588_tailDefects_eq (H V : Finset (Fin 3 × Fin 3))
    (p : Fin 3 → Fin 3) (xs : List (Fin 3 → Fin 3)) :
    HardinA229588.tailDefects H V p xs = DefectTransfer.tailDefects H V p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons t ts ih =>
      simp only [HardinA229588.tailDefects, DefectTransfer.tailDefects,
        HardinA229588.bondDefects, DefectTransfer.bondDefects, ih]

private theorem hardinA229588_defects_eq (H V : Finset (Fin 3 × Fin 3))
    (xs : List (Fin 3 → Fin 3)) :
    HardinA229588.defects H V xs = DefectTransfer.defects H V xs := by
  cases xs with
  | nil => rfl
  | cons p ps =>
      simp only [HardinA229588.defects, DefectTransfer.defects,
        HardinA229588.bondDefects, DefectTransfer.bondDefects, hardinA229588_tailDefects_eq]

private theorem hardinA229588_count_eq (n : ℕ) :
    HardinA229588.count n = HardinA229588Strip.a n := by
  unfold HardinA229588.count HardinA229588Strip.a
  apply congrArg Finset.card
  ext A
  -- Expose both filter predicates before rewriting their conditions.
  refine Iff.trans Finset.mem_filter (Iff.trans ?_ (Iff.symm Finset.mem_filter))
  simp only [Finset.mem_univ, true_and, hardinA229588_defects_eq,
    HardinA229588.withinColumn, HardinA229588Strip.horizontal,
    HardinA229588.betweenColumns, HardinA229588Strip.between,
    HardinA229588.canonical, Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simp only [hardinA229588_count_eq]
  exact HardinA229588Strip.result t

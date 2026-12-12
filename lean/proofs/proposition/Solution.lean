-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S1.Words.Patterns.Separable.RecordAllIndex

namespace CKZRecordPeakRepair

open D5.S1.Words.Patterns.Separable

private theorem avoids_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    CKZRecordPeak.Avoids π ↔ CutFactorization.Avoids π := by
  unfold CKZRecordPeak.Avoids CutFactorization.Avoids CKZRecordPeak.Contains
    D5.S1.Words.Patterns.DerangementRatioNonconvergence.Contains
  rfl

private theorem directCut_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    CKZRecordPeak.HasProperDirectCut π ↔ MinimumCutKernel.HasProperCut false π := by
  simp only [CKZRecordPeak.HasProperDirectCut, MinimumCutKernel.HasProperCut,
    CutFactorization.Cut, Bool.false_eq_true, if_false]

private theorem rmax_eq {n : ℕ} : @CKZRecordPeak.rmax n = @RecordPeak.rmax n := by
  funext π
  unfold CKZRecordPeak.rmax RecordPeak.rmax
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  unfold RecordPeak.IsRightMaximum
  rfl

private theorem lmin_eq {n : ℕ} : @CKZRecordPeak.lmin n = @RecordTransport.lmin n := by
  funext π
  unfold CKZRecordPeak.lmin RecordTransport.lmin
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  unfold RecordTransport.IsLeftMinimum
  rfl

private theorem lmax_eq {n : ℕ} : @CKZRecordPeak.lmax n = @RecordTransport.lmax n := by
  funext π
  unfold CKZRecordPeak.lmax RecordTransport.lmax
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  unfold RecordTransport.IsLeftMaximum
  rfl

private theorem rmin_eq {n : ℕ} : @CKZRecordPeak.rmin n = @RecordTransport.rmin n := by
  funext π
  unfold CKZRecordPeak.rmin RecordTransport.rmin
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  unfold RecordTransport.IsRightMinimum
  rfl

-- The equivalences preserve the underlying permutation at each subtype layer.
private theorem fiberCard_eq {n : ℕ} {P Q : Equiv.Perm (Fin n) → Prop}
    (hP : ∀ π, P π ↔ Q π) (stat : Equiv.Perm (Fin n) → ℕ) (k : ℕ) :
    Nat.card {π : {π : CKZRecordPeak.Avoider n // P π.val} // stat π.val.val = k} =
      Nat.card {π : {π : CutFactorization.Avoider n // Q π.val} // stat π.val.val = k} := by
  let avoiders : CKZRecordPeak.Avoider n ≃ CutFactorization.Avoider n :=
    Equiv.subtypeEquivRight (fun π => avoids_iff π)
  let carriers : {π : CKZRecordPeak.Avoider n // P π.val} ≃
      {π : CutFactorization.Avoider n // Q π.val} :=
    Equiv.subtypeEquiv avoiders (fun π => hP π.val)
  exact Nat.card_congr (Equiv.subtypeEquiv carriers (fun _ => Iff.rfl))

private theorem irreducibleCount_eq {n : ℕ} {stat upstreamStat : Equiv.Perm (Fin n) → ℕ}
    (hstat : stat = upstreamStat) (k : ℕ) :
    CKZRecordPeak.irreducibleCount n stat k = RecordTransport.irreducibleCount n upstreamStat k := by
  subst upstreamStat
  by_cases hn : n = 0
  · simp only [CKZRecordPeak.irreducibleCount, RecordTransport.irreducibleCount, if_pos hn]
  · simpa only [CKZRecordPeak.irreducibleCount, RecordTransport.irreducibleCount, if_neg hn] using
      fiberCard_eq (P := fun π => ¬CKZRecordPeak.HasProperDirectCut π)
        (Q := fun π => ¬MinimumCutKernel.HasProperCut false π)
        (fun π => not_congr (directCut_iff π)) stat k

private theorem reducibleCount_eq {n : ℕ} {stat upstreamStat : Equiv.Perm (Fin n) → ℕ}
    (hstat : stat = upstreamStat) (k : ℕ) :
    CKZRecordPeak.reducibleCount n stat k = RecordTransport.reducibleCount n upstreamStat k := by
  subst upstreamStat
  unfold CKZRecordPeak.reducibleCount RecordTransport.reducibleCount
  exact fiberCard_eq (fun π => directCut_iff π) stat k

end CKZRecordPeakRepair

open D5.S1.Words.Patterns.Separable CKZRecordPeakRepair in
theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n hn
  simpa only [irreducibleCount_eq (rmax_eq (n := n)), irreducibleCount_eq (lmin_eq (n := n)),
    reducibleCount_eq (lmax_eq (n := n)), reducibleCount_eq (rmin_eq (n := n))] using
    RecordAllIndex.actual_ckz_conjecture_two n hn

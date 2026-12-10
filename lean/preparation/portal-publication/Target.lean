import Mathlib

/-- Classical pattern containment through an increasing choice of positions. -/
def CKZRecordPeak.Contains {k n : ℕ} (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ i j, σ i < σ j ↔ π (f i) < π (f j)

/-- The pattern 2413 in zero-based encoding. -/
def CKZRecordPeak.pattern2413 : Equiv.Perm (Fin 4) where
  toFun := ![1, 3, 0, 2]
  invFun := ![2, 0, 3, 1]
  left_inv := by decide
  right_inv := by decide

/-- The pattern 3142 in zero-based encoding. -/
def CKZRecordPeak.pattern3142 : Equiv.Perm (Fin 4) where
  toFun := ![2, 0, 3, 1]
  invFun := ![1, 3, 0, 2]
  left_inv := by decide
  right_inv := by decide

def CKZRecordPeak.Avoids {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬CKZRecordPeak.Contains CKZRecordPeak.pattern2413 π ∧
  ¬CKZRecordPeak.Contains CKZRecordPeak.pattern3142 π

abbrev CKZRecordPeak.Avoider (n : ℕ) :=
  {π : Equiv.Perm (Fin n) // CKZRecordPeak.Avoids π}

/-- A cut with nonempty blocks, with every prefix value below every suffix value. -/
def CKZRecordPeak.HasProperDirectCut {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ cut : ℕ, 0 < cut ∧ cut < n ∧
    ∀ i j : Fin n, i.val < cut → cut ≤ j.val → π i < π j

abbrev CKZRecordPeak.Indecomposable (n : ℕ) :=
  {π : CKZRecordPeak.Avoider n // ¬CKZRecordPeak.HasProperDirectCut π.val}

abbrev CKZRecordPeak.Decomposable (n : ℕ) :=
  {π : CKZRecordPeak.Avoider n // CKZRecordPeak.HasProperDirectCut π.val}

noncomputable def CKZRecordPeak.rmax {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n => ∀ j : Fin n, i < j → π j < π i)).card

noncomputable def CKZRecordPeak.lmin {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n => ∀ j : Fin n, j < i → π i < π j)).card

noncomputable def CKZRecordPeak.lmax {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n => ∀ j : Fin n, j < i → π j < π i)).card

noncomputable def CKZRecordPeak.rmin {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin n => ∀ j : Fin n, i < j → π i < π j)).card

/-- Counts the positive-length irreducible class at exactly k records. -/
noncomputable def CKZRecordPeak.irreducibleCount (n : ℕ) (stat : Equiv.Perm (Fin n) → ℕ)
    (k : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.card {π : CKZRecordPeak.Indecomposable n // stat π.val.val = k}

/-- Counts the reducible class at exactly k records. -/
noncomputable def CKZRecordPeak.reducibleCount (n : ℕ) (stat : Equiv.Perm (Fin n) → ℕ)
    (k : ℕ) : ℕ :=
  Nat.card {π : CKZRecordPeak.Decomposable n // stat π.val.val = k}

open CKZRecordPeak (irreducibleCount reducibleCount rmax lmin lmax rmin) in
/-- Chen, Kitaev and Zhang, Conjecture 2. The four distributions have a weak peak at three. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 5 ≤ n →
    (∀ (k : ℕ), k < 3 →
      irreducibleCount n rmax k ≤ irreducibleCount n rmax (k + 1) ∧
      irreducibleCount n lmin k ≤ irreducibleCount n lmin (k + 1) ∧
      reducibleCount n lmax k ≤ reducibleCount n lmax (k + 1) ∧
      reducibleCount n rmin k ≤ reducibleCount n rmin (k + 1)) ∧
    (∀ (k : ℕ), 3 ≤ k →
      irreducibleCount n rmax (k + 1) ≤ irreducibleCount n rmax k ∧
      irreducibleCount n lmin (k + 1) ≤ irreducibleCount n lmin k ∧
      reducibleCount n lmax (k + 1) ≤ reducibleCount n lmax k ∧
      reducibleCount n rmin (k + 1) ≤ reducibleCount n rmin k) ∧
    (∀ (k : ℕ),
      irreducibleCount n rmax k ≤ irreducibleCount n rmax 3 ∧
      irreducibleCount n lmin k ≤ irreducibleCount n lmin 3 ∧
      reducibleCount n lmax k ≤ reducibleCount n lmax 3 ∧
      reducibleCount n rmin k ≤ reducibleCount n rmin 3)

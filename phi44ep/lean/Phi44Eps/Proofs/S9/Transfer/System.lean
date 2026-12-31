module

public import Phi44Eps.Statements.S9.BackwardPath
public import Phi44Eps.Proofs.S9.PathPosed.Drift
public import Phi44Eps.Proofs.S9.Transfer.LogZControl
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.Covariance.LowOrder
import Phi44Eps.Proofs.S9.PathPosed.Kernels

/-!
# The systems of the two situations

`IsLawSystem B a b D` collects what the construction of the path in the formula e.src.transfer uses of the systems of the two situations of Theorem 9.10: the drift is a sum over one or two laws on `ℤ³` with the points `ρ(i,y)`, the factors `κ_i` of the source and the factors
`ν_i` of the length; the kernel decays exponentially; the derivatives of the logarithms of the partition functions satisfy the bounds of Proposition 9.3.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-- The data of a system: the parameters of the laws, the points, the kernels and the constants. -/
structure LawData (X I : Type) where
  ε : ℝ
  g : I → ℝ≥0∞
  lam : I → ℝ
  ν : I → ℝ
  κ : I → ℝ
  e : I → ℝ
  ρ : I × Site → X
  q : ℝ → X → I × Site → ℝ
  Q : I → ℝ → Site → ℝ
  s : I → ℝ
  C₀ : ℝ
  C : I → ℝ
  Cl : I → ℕ → ℝ
  cl : I → ℕ → ℝ
  qb : X → I × Site → ℝ≥0∞
  G : I → Site → ℝ≥0∞

variable {X I : Type}

/-- The mean of the `i`-th law. -/
@[expose] noncomputable def LawData.mean (D : LawData X I) (i : I) (u : ℝ) (h : Field) : Site → ℝ := fieldMean (cutLaw D.ε (D.g i) (D.lam i) (D.ν i * u) h)

/-- The covariance of the `i`-th law. -/
@[expose] noncomputable def LawData.cov (D : LawData X I) (i : I) (u : ℝ) (h : Field) : Site → Site → ℝ := fieldCov (cutLaw D.ε (D.g i) (D.lam i) (D.ν i * u) h)

/-- The weight on `X`. -/
@[expose] noncomputable def posWeight (B : BackwardSystem X) (x : X) : ℝ := 1 + ‖B.pos x‖

theorem one_le_posWeight (B : BackwardSystem X) (x : X) : 1 ≤ posWeight B x := le_add_of_nonneg_right (norm_nonneg _)

theorem posWeight_pos (B : BackwardSystem X) (x : X) : 0 < posWeight B x := one_pos.trans_le (one_le_posWeight B x)

/-- The properties of a system. -/
structure IsLawSystem [Fintype I] (B : BackwardSystem X) (a b : ℝ) (D : LawData X I) : Prop where
  eps : D.ε ∈ Set.Icc (0 : ℝ) (1 / 5)
  pos_start : 0 < a
  le : a ≤ b
  data : IsDriftData (posWeight B) a b D.ρ (fun u x j => D.q u x j / u) D.qb D.G D.mean D.cov
  law : ∀ i, LawBounds D.ε (D.g i) (D.lam i) (D.C i) (D.Cl i) (D.cl i) (Set.Icc (D.ν i * a) (D.ν i * b))
  factor_pos : ∀ i, 0 < D.ν i
  one_le : ∀ i, 1 ≤ D.ν i * a
  drift : ∀ u h x, B.drift u h x = sumDrift D.ρ D.κ D.q D.mean u h x
  response : ∀ u h v x, B.response u h v x = sumResponse D.ρ D.κ D.q D.cov u h v x
  kernel : ∀ i u y y', D.κ i * D.κ i * B.kernel u (D.ρ (i, y)) (D.ρ (i, y')) = D.Q i u (y - y')
  kernel_cont : ∀ x y, ContinuousOn (fun u => B.kernel u x y / u) (Set.Icc a b)
  coeff_cont : ∀ x j, ContinuousOn (fun u => D.q u x j) (Set.Icc a b)
  rate_pos : ∀ i, 0 < D.s i
  const_nonneg : 0 ≤ D.C₀
  coeff_le : ∀ u ∈ Set.Icc a b, ∀ x i z, |D.q u x (i, z)| ≤ D.C₀ * Real.exp (-(D.s i * ‖B.pos x - B.pos (D.ρ (i, z))‖))
  scale_pos : ∀ i, 0 < D.e i
  pos_sub : ∀ i z z', ‖B.pos (D.ρ (i, z)) - B.pos (D.ρ (i, z'))‖ = D.e i * siteNorm (z - z')
  pos_norm : ∀ i z, ‖B.pos (D.ρ (i, z))‖ = D.e i * siteNorm z
  wellPosed : IsWellPosedBackward B a b

/-! ### The derivatives of the orders one and two -/

theorem logZJet_single (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) (h : Field) (x : Fin 1 → Site) : logZJet ε g lam r 1 h (deltas x) = fieldMean (cutLaw ε g lam r h) (x 0) := logZDeriv_single _ x

theorem LawData.mean_eq (D : LawData X I) (i : I) (u : ℝ) (h : Field) (z : Site) : D.mean i u h z = logZJet D.ε (D.g i) (D.lam i) (D.ν i * u) 1 h (deltas fun _ => z) := by
  rw [logZJet_single]
  rfl

theorem deltas_pair (x y : Site) : deltas ![x, y] = ![Pi.single x 1, Pi.single y 1] := by
  funext i
  fin_cases i <;> rfl

variable [Fintype I] {B : BackwardSystem X} {a b : ℝ} {D : LawData X I}

section
variable (H : IsLawSystem B a b D)
include H

theorem IsLawSystem.pos {u : ℝ} (hu : u ∈ Set.Icc a b) : 0 < u := H.pos_start.trans_le hu.1

theorem IsLawSystem.mem (i : I) {u : ℝ} (hu : u ∈ Set.Icc a b) : D.ν i * u ∈ Set.Icc (D.ν i * a) (D.ν i * b) := ⟨mul_le_mul_of_nonneg_left hu.1 (H.factor_pos i).le, mul_le_mul_of_nonneg_left hu.2 (H.factor_pos i).le⟩

theorem IsLawSystem.cov_eq (i : I) {u : ℝ} (hu : u ∈ Set.Icc a b) {h : Field} (hh : IsSource h) (z y : Site) : D.cov i u h z y = logZJet D.ε (D.g i) (D.lam i) (D.ν i * u) 2 h (deltas ![z, y]) := by
  have h1 := (LogZ.cutLaw_exists H.eps (H.law i).param (mul_pos (H.factor_pos i) (H.pos hu)) ((H.law i).chi _ (H.mem i hu)) hh).2
  rw [deltas_pair]
  exact (SourceCov.logZDeriv_pair h1 z y).symm

/-- The covariances decay exponentially, uniformly in the length and the source. -/
theorem IsLawSystem.exists_cov_le (i : I) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ u ∈ Set.Icc a b, ∀ h, IsSource h → ∀ z y, |D.cov i u h z y| ≤ C * Real.exp (-(c * siteNorm (z - y))) := by
  obtain ⟨C, c, hC, hc, h1⟩ := (H.law i).exists_higher H.eps (Set.Icc_subset_Icc_left (H.one_le i)) (le_refl 2)
  refine ⟨C, c, hC, hc, fun u hu h hh z y => ?_⟩
  rw [H.cov_eq i hu hh]
  refine (h1 _ (H.mem i hu) h hh _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hc.le))) hC)
  have h2 : siteNorm (z - y) = dist (siteToSpace z) (siteToSpace y) := by rw [dist_eq_norm, ← siteToSpace_sub]; rfl
  rw [h2]
  exact Metric.dist_le_diam_of_mem (Set.finite_range _).isBounded ⟨0, rfl⟩ ⟨1, rfl⟩

/-- The source of the `i`-th law. -/
theorem IsLawSystem.isSource (i : I) {f : X → ℝ} (hf : Grows (posWeight B) f) : IsSource (PathPosed.lawSource D.ρ D.κ i f) := by
  obtain ⟨A, hA⟩ := H.data.grows_source (κ := D.κ) hf i
  exact ⟨A, fun x => by rw [pow_one]; exact hA x⟩

end

end Phi44Eps.Proofs.Transfer

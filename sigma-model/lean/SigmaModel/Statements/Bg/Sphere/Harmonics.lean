module

public import SigmaModel.Statements.Bg.Sphere.Calculus
public import SigmaModel.Statements.Bg.Gauss.SphereChart

/-!
# b.harmonics

t.point/i and l.point.heat use the normalized traceless tensor and its homogeneous
extension (L458–464, L7680–7698). l.point.early uses the eigenvalue and energy at
time zero (L7748). u.s1719.corr-positive contracts each component against a
symmetric traceless tensor (L7811). u.s89.zonal uses the fixed line of the
stabilizer (L3383). e.spin.linear, u.s89.expand and l.spin.contraction/ii
use the smooth extension and the tangential chart trace (L3389–3393, L3472–3498).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel.Bg

noncomputable section

/-- Ordinary Euclidean tensor components, with the full ordered-index inner product. -/
abbrev SpinTensor (n l : ℕ) := EuclideanSpace ℝ (Fin l → Fin n)

/-- Symmetry and a zero contraction in the first two indices, when present. -/
def IsSymmetricTraceless {n l : ℕ} (T : SpinTensor n l) : Prop :=
  (∀ (σ : Fin l ≃ Fin l) i, T (i ∘ σ) = T i) ∧
  ∀ (h : 2 ≤ l) (i : Fin l → Fin n),
    (∑ j : Fin n, T (Function.update (Function.update i ⟨0, by omega⟩ j)
      ⟨1, by omega⟩ j)) = 0

/-- The tensor power in ambient coordinates. -/
def spinPower {n : ℕ} (l : ℕ) (v : Amb n) : SpinTensor n l :=
  WithLp.toLp 2 fun i => ∏ a, v (i a)

/-- The action by an orthogonal map in every tensor index. -/
def tensorRot {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (T : SpinTensor n l) : SpinTensor n l :=
  WithLp.toLp 2 fun i => ∑ j, T j *
    ∏ a, g (EuclideanSpace.single (j a) 1) (i a)

/-- Apply a supplied orthogonal projection and positive normalization to the tensor power. -/
def spinHarmonic {n l : ℕ} (P : SpinTensor n l →L[ℝ] SpinTensor n l)
    (c : ℝ) (v : Amb n) : SpinTensor n l :=
  c • P (spinPower l v)

/-- Specification of the orthogonal projection and the spin-independent normalization. -/
def IsSpinHarmonic {n l : ℕ} (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ) : Prop :=
  0 < c ∧
    (∀ T, IsSymmetricTraceless (P T) ∧
      ∀ S, IsSymmetricTraceless S → inner ℝ (T - P T) S = 0) ∧
    ∀ q : Sph n, ‖spinHarmonic P c q‖ = 1

/-- Existence of the projection and normalization depends only on (n,l).
The paper has (nge3) at L198. Nonvanishing already holds for two coordinate
axes by testing against the real part of ((x_1+i x_2)^l). Degree zero is included. -/
def Harmonics.Stmt : Prop :=
  ∀ (n l : ℕ), 2 ≤ n →
    ∃ (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ), IsSpinHarmonic P c

/-- Laplacian in the rotation frame, with the sign of the diffusion generator. -/
def spinLaplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (F : Amb n → E) (q : Amb n) : E :=
  ∑ a : RotPlane n, fderiv ℝ
    (fun z => fderiv ℝ F z (planeGenerator a z)) q (planeGenerator a q)

/-- Smoothness of the displayed polynomial, rotation equivariance and eigenvalue.
The same eigenvalue gives the squared pointwise gradient norm because the
sphere restriction has constant norm. The mean-zero assertion takes (l>0). -/
def HarmonicIdentities.Stmt : Prop :=
  ∀ (n l : ℕ), 2 ≤ n →
    ∀ (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ), IsSpinHarmonic P c →
    let H := spinHarmonic P c
    let ev : ℝ := (l : ℝ) * ((l : ℝ) + n - 2)
    ContDiff ℝ ∞ H ∧
    (∀ (t : ℝ) v, H (t • v) = t ^ l • H v) ∧
    (∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) v, H (g v) = tensorRot g (H v)) ∧
    (∀ q : Sph n, spinLaplacian H q = -ev • H q ∧
      (∑ a : RotPlane n, ‖fderiv ℝ H (q : Amb n) (planeGenerator a q)‖ ^ 2) = ev) ∧
    (0 < l → (∫ q : Sph n, H q ∂sphUnif n) = 0)

/-- Each harmonic component contracts against a symmetric traceless tensor, as
used in the pairing argument of L7811. The coefficient tensor depends only on
the projection, normalization and component index. -/
def HarmonicComponents.Stmt : Prop :=
  ∀ (n l : ℕ) (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ),
    IsSpinHarmonic P c → ∀ i : Fin l → Fin n,
      ∃ T : SpinTensor n l, IsSymmetricTraceless T ∧
        ∀ v : Amb n, spinHarmonic P c v i = inner ℝ T (spinPower l v)

/-- The line fixed by every orthogonal transformation fixing the pole, in the
symmetric traceless tensor space. This is the stabilizer used at L3383.
Its kernel is the normalized zonal function `inner ℝ (H e) (H v)`. -/
def HarmonicZonal.Stmt : Prop :=
  ∀ (n l : ℕ), 2 ≤ n →
    ∀ (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ), IsSpinHarmonic P c →
    ∀ (e : Sph n) (T : SpinTensor n l), IsSymmetricTraceless T →
      (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, g e = (e : Amb n) → tensorRot g T = T) →
      T = inner ℝ (spinHarmonic P c e) T • spinHarmonic P c e

/-- Tangent trace of the Hessian of the graph chart at the pole, as required
at L3498. The caller takes any orthonormal tangent frame there. -/
def HarmonicChartTrace.Stmt : Prop :=
  ∀ (n l : ℕ), 2 ≤ n →
    ∀ (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ), IsSpinHarmonic P c →
    ∀ (e : Sph n) {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (SpinTangent e)),
      let H := spinHarmonic P c
      (∑ i, iteratedFDeriv ℝ 2 (H ∘ spinGraphChart e) 0 ![B i, B i]) =
        (-(l : ℝ) * ((l : ℝ) + n - 2)) • H e

end

end SigmaModel.Bg

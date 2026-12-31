module

public import SigmaModel.Proofs.Step.LowExpansion.NumeratorTaylor
public import SigmaModel.Proofs.Step.LowExpansion.TangentJets
public import SigmaModel.Proofs.Step.LowExpansion.PolynomialJets

/-! The full multiplied exponent has polynomially bounded joint derivatives through order
sixteen along the Taylor segment (L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical PolynomialSums LiftFlatScore

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X']

/-- The weighted origin sums and the absolutely summable retained coefficients. -/
structure OriginMass (I : SigmaModel.FormalInput X X') (R : ℝ) : Prop where
  sites : ∀ Y, ∑' x, |I.siteWeight Y x| ≤ R
  rows : ∀ Y, ∑' h, |I.rowWeight Y h| ≤ R
  bonds : ∀ Y, ∑' f, |I.bondWeight Y f| ≤ R
  normals : ∀ Y, ∑' h, |I.normalWeight Y h| ≤ R
  templates : ∀ p ∈ polyOrders, ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
    |I.poly p.1 p.2 r| * (1+|compensation r|) ≤ R

namespace FormalInput

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : E → Leg X X' → Amb n) (τ : E → ℝ)
  (x : E) (R : ℝ) (D : ParameterData (r := 16) I φ τ x R)
  (hO : OriginStencils I) (hB : OriginMass I R)

include D hO hB in
theorem old_template_jet (p : ℕ × ℕ) (hp : p ∈ polyOrders) (o : X) :
    LiftFlatScore.JetAt 16 (fun z => ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
      I.poly p.1 p.2 r • pathPoly I (φ z) o r (τ z)) x (R^18000025) := by
  classical
  let S := (hO.templates p hp).toFinset
  have hz (r : Fin p.2 → Site 0 0 × Site 0 0) (hr : r ∉ S) : I.poly p.1 p.2 r = 0 := by
    by_contra hn
    exact hr ((Set.Finite.mem_toFinset (hO.templates p hp)).mpr hn)
  have h : p.2 ≤ 3 := by
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  have hh := jet_weighted_sum S
    (fun r z => I.poly p.1 p.2 r • pathPoly I (φ z) o r (τ z))
    (fun r => |I.poly p.1 p.2 r| * (1+|compensation r|)) (R^18000024)
    (fun r hr => by funext z; simp [hz r hr])
    (fun r _ => by simpa only [Real.norm_eq_abs,mul_assoc] using
      (poly_jet I φ τ x R D o h r).smul (I.poly p.1 p.2 r))
  have hmass : (∑ r ∈ S, |I.poly p.1 p.2 r| *(1+|compensation r|)) ≤ R := by
    have he : (∑' r : Fin p.2 → Site 0 0 × Site 0 0,
        |I.poly p.1 p.2 r| *(1+|compensation r|)) =
        ∑ r ∈ S, |I.poly p.1 p.2 r| *(1+|compensation r|) :=
      tsum_eq_sum fun r hr => by simp [hz r hr]
    exact he ▸ hB.templates p hp
  apply hh.mono
  calc
    _ ≤ R*R^18000024 := mul_le_mul_of_nonneg_right hmass
      (pow_nonneg (by linarith [D.composition.two]) _)
    _ = R^18000025 := by rw [mul_comm]; exact (pow_succ R 18000024).symm

include D in
theorem time_pow_jet (k : ℕ) :
    LiftFlatScore.JetAt 16 (fun z => (τ z)^k) x (R^(2*k)) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  induction k with
  | zero => simpa using LiftFlatScore.JetAt.const 16 (1:ℝ) x
  | succ k ih =>
    have ht : LiftFlatScore.JetAt 16 τ x (R^1) := by simpa using D.time
    simpa only [pow_succ, show 2*(k+1) = 2*k+1+1 by omega] using
      jet_pow_mul ih ht hR D.composition.binom

include D hO hB in
theorem old_jet (Y : X') :
    LiftFlatScore.JetAt 16 (fun z => pathOld I (φ z) Y (τ z)) x (R^18000036) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have hh (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
      LiftFlatScore.JetAt 16 (fun z => (τ z)^(2+2*p.1-2*p.2) *
        ∑' o, I.siteWeight Y o • ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
          I.poly p.1 p.2 r • pathPoly I (φ z) o r (τ z)) x (R^18000035) := by
    have hk : 2+2*p.1-2*p.2 ≤ 4 := by
      simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    have h := jet_pow_kernel I.siteWeight hO.sites Y _ (hB.sites Y)
      (old_template_jet I φ τ x R D hO hB p hp) hR
    exact jet_pow_mono (jet_pow_mul (time_pow_jet I φ τ x R D _) h hR D.composition.binom) hR
      (by omega)
  have h := LiftFlatScore.JetAt.sum polyOrders hh
  apply h.mono
  rw [Finset.sum_const, nsmul_eq_mul, show polyOrders.card = 5 by decide]
  have hb := D.composition.binom
  norm_num at hb
  calc
    _ ≤ R*R^18000035 := mul_le_mul_of_nonneg_right
      ((show (5:ℝ) ≤ 65536 by norm_num).trans hb) (by positivity)
    _ = R^18000036 := by rw [mul_comm]; exact (pow_succ R 18000035).symm

include D hO hB in
theorem numerator_jet (Y : X') :
    LiftFlatScore.JetAt 16 (fun z => pathNumerator I (φ z) Y (τ z)) x (R^18000050) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have ha := jet_pow_mul (time_pow_jet I φ τ x R D 2)
    (jet_pow_kernel I.siteWeight hO.sites Y _ (hB.sites Y)
      (area_jet I φ τ x R D) hR) hR D.composition.binom
  have hc := jet_pow_kernel I.bondWeight hO.bonds Y _ (hB.bonds Y)
    (fun f => jet_pow_add (cross_jet I φ τ x R D f) (defect_jet I φ τ x R D f)
      D.composition.two) hR
  have hn := jet_pow_kernel I.normalWeight hO.normals Y _ (hB.normals Y)
    (normal_jet I φ τ x R D) hR
  have hs := jet_pow_kernel I.rowWeight hO.rows Y _ (hB.rows Y)
    (squares_jet I φ τ x R D) hR
  have htrace := jet_pow_mul (time_pow_jet I φ τ x R D 2)
    (jet_pow_kernel I.siteWeight hO.sites Y _ (hB.sites Y)
      (trace_jet I φ τ x R D) hR) hR D.composition.binom
  have ht := jet_pow_kernel I.siteWeight hO.sites Y _ (hB.sites Y)
    (fun i => jet_pow_sub
      (tangent_jet I φ τ x R D (fun z => pathChart I (φ z)) (chart_jet I φ τ x R D) i)
      (tangent_jet I φ τ x R D (fun z => pathMean I (φ z)) (mean_jet I φ τ x R D) i)
      D.composition.two) hR
  have hscale {f : E → ℝ} {a : ℕ} (hf : LiftFlatScore.JetAt 16 f x (R^a)) :
      LiftFlatScore.JetAt 16 (fun z => (1/2:ℝ) • f z) x (R^a) :=
    (hf.smul (1/2)).mono (mul_le_of_le_one_left (by positivity) (by norm_num))
  have h := jet_pow_sub (jet_pow_add (jet_pow_sub (jet_pow_sub
    (jet_pow_sub (jet_pow_sub ha hc D.composition.two) hn D.composition.two)
    (old_jet I φ τ x R D hO hB Y) D.composition.two)
    (hscale hs) D.composition.two) (hscale htrace) D.composition.two) (hscale ht) D.composition.two
  exact jet_pow_mono h hR (by decide)

end FormalInput

end SigmaModel.LowExpansionAux

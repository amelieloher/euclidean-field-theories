module

public import Phi44Eps.Proofs.S1314.Sources.Response
public import Phi44Eps.Proofs.S1314.Sources.Mass
public import Phi44Eps.Proofs.S8.Mass.Response
import Phi44Eps.Proofs.S1314.Sources.MassFormula
import Phi44Eps.Proofs.S5.FiniteSet.Groups
import Phi44Eps.Proofs.S6.Cube.Compare
import Phi44Eps.Proofs.S8.Mass.IsingDerivative
import Phi44Eps.Proofs.S8.Mass.Kernels
import Phi44Eps.Proofs.S8.Replica.Main
import Phi44Eps.Proofs.S8.Response.Derivatives
import Phi44Eps.Proofs.S9.Covariance.LowOrder
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.PathPosed.FreeMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The sums over the second derivatives at zero source

Paper `paper/phi44eps.tex`, lines 5194–5196: "`θ_R[F_{r,R}] = 1`, and if `T_R` is the derivative of `log Z_R` in a parameter, then `θ_R[T_R]` is that of `log χ_R`." For the insertion this is `χ_R' = ∑_x G_R'(x)` of Section 8. For the bare mass
the sum over `x` of the second derivatives is `∑_z P(z) 𝒯(z)` with the sums `𝒯` over two copies of Section 8, and the formulas for `∂_λ χ_R` there have the same right side.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

theorem tsum_pairJet_two (hp : IsFlowParam ε g lam) {Q : Site → ℝ} (hQ : IsInsertion Q) (hd : DecaysExponentially Q) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∑' x : Site, pairJet Q (cutLaw ε g lam R) 2 0 ![Pi.single 0 1, Pi.single x 1] = ∑' i, Q i * InsertionMass.pairSum ε g lam R i := by
  rw [tsum_congr fun x => pairJet_two_eq hp hQ hd hR hχ x, ← (InsertionResponse.insertionSeriesConverge hp hQ hd hR hχ).chi_eq, (InsertionMass.insertedChi_eq_sum hp hR hχ hQ.1 hQ.2.1 hQ.2.2).2]

/-- `θ_R[E_{R,h}[𝓑_r]] = θ_{r,R}`. -/
theorem jetResponse_insertionJet (hp : IsFlowParam ε g lam) {r : ℝ} (hr : 0 < r) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : jetResponse ε g lam R (insertionJet ε g lam R r) = response ε g lam R r := by
  have hQ := InsertionResponse.isInsertion_flowKernel hp hr
  have hd := InsertionResponse.decays_flowKernel hp hr
  rw [jetResponse, insertionJet_eq, tsum_congr fun x => pairJet_two_eq hp hQ hd hR hχ x, ← (InsertionResponse.insertionSeriesConverge hp hQ hd hR hχ).chi_eq, response, div_eq_inv_mul]

theorem response_pos (hp : IsFlowParam ε g lam) {r : ℝ} (hr : 0 < r) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : 0 < response ε g lam R r :=
  div_pos (InsertionResponse.insertedChi_pos hp hR hχ hr) (InsertionResponse.insertionSeriesConverge hp (InsertionResponse.isInsertion_flowKernel hp hr) (InsertionResponse.decays_flowKernel hp hr) hR hχ).chi_pos

private theorem isInsertion_unit : IsInsertion (Pi.single 0 1) := by
  refine ⟨fun x => ?_, fun x => ?_, summable_of_ne_finset_zero (s := {0}) fun x hx => Pi.single_eq_of_ne (by simpa using hx) _⟩
  · by_cases hx : x = 0
    · rw [hx, Pi.single_eq_same]; exact zero_le_one
    · rw [Pi.single_eq_of_ne hx]
  · by_cases hx : x = 0
    · rw [hx, neg_zero]
    · rw [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne (neg_ne_zero.2 hx)]

private theorem decays_unit : DecaysExponentially (Pi.single 0 1) :=
  ⟨1, one_pos, summable_of_ne_finset_zero (s := {0}) fun x hx => by rw [Pi.single_eq_of_ne (by simpa using hx), zero_mul]⟩

private theorem tsum_unit (F : Site → ℝ) : ∑' i, (Pi.single 0 1 : Site → ℝ) i * F i = F 0 := by
  rw [tsum_eq_single 0 fun i hi => by rw [Pi.single_eq_of_ne hi, zero_mul], Pi.single_eq_same, one_mul]

/-- The second derivatives of `log Z_R` at zero source are the two-point function. -/
theorem logJet_two (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (x : Site) :
    logJet (cutLaw ε g lam R) 2 0 ![Pi.single 0 1, Pi.single x 1] = twoPoint (cutLaw ε g lam R 0) x := by
  have hz : IsSource 0 := ⟨0, fun y => by simp⟩
  have hE := (LogZ.cutLaw_exists hε hgb hR hχ hz).2
  rw [logJet, SourceCov.logZDeriv_pair hE, PathPosed.fieldCov_eq hE, integral_spin_eq_zero hε hgb hR, zero_mul, sub_zero, twoPoint]

private theorem decays_bond (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 1 ≤ R) : DecaysExponentially (bondKernel ε R) := by
  obtain ⟨C, hC, H⟩ := exists_interaction_le R
  have h1 : Summable fun x : Site => Real.exp (-(1 / 2 * siteNorm x)) := by
    refine (ENNReal.summable_toReal (FiniteSet.tsum_exp_siteNorm_lt_top (t := 1 / 2) (by norm_num)).ne).congr fun x => ENNReal.toReal_ofReal (Real.exp_pos _).le
  refine ⟨1 / 2, by norm_num, .of_norm_bounded (h1.mul_left C) fun x => ?_⟩
  have h2 : |bondKernel ε R x| ≤ C * Real.exp (-(1 * siteNorm x)) := by
    by_cases hx : x = 0
    · rw [hx, bondKernel, ite_eq_left rfl, abs_zero]
      positivity
    · rw [bondKernel_eq_interactionKernel ε 0 R hx]
      exact H ε hε R ⟨hR, le_rfl⟩ x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  exact congrArg (fun t => C * Real.exp t) (by ring)

section

variable {C : ℝ} {Cl cl : ℕ → ℝ} {r R₁ : ℝ} (hp : IsFlowParam ε g lam) (hr : 1 ≤ r) (H : LawBounds ε g lam C Cl cl (Set.Ico r R₁)) (hR : R ∈ Set.Ico r R₁)
include hp hr H hR

theorem summable_insertion_two : Summable fun x : Site => insertionJet ε g lam R r 2 0 ![Pi.single 0 1, Pi.single x 1] := by
  have hε := InsertionMass.range hp
  obtain ⟨C', hC'⟩ := rapid_pairJet (lawFam_below hε hr H hR.2) (fastFam_flowKernel_const ε (one_pos.trans_le hr) _) 2 one_le_two 4
  exact summable_second (hC' R ⟨hR.1, le_rfl⟩)

private theorem summable_mass_two : Summable fun x : Site => pairJet (massKernel ε g R) (cutLaw ε g lam R) 2 0 ![Pi.single 0 1, Pi.single x 1] := by
  have hε := InsertionMass.range hp
  obtain ⟨C', hC'⟩ := rapid_pairJet (lawFam_below hε hr H hR.2) (fastFam_massKernel (εs := fun _ => ε) (gs := fun _ => g) (Rs := id) R (fun _ _ => hε) fun t (ht : t ∈ Set.Icc r R) => ⟨hr.trans ht.1, ht.2⟩) 2 one_le_two 4
  exact summable_second (hC' R ⟨hR.1, le_rfl⟩)

/-- `∑_x` of the second derivatives of the quadratic part of `-∂_λ log Z_R`. -/
private theorem tsum_mass_two : ∑' x : Site, pairJet (massKernel ε g R) (cutLaw ε g lam R) 2 0 ![Pi.single 0 1, Pi.single x 1] =
    open Classical in if g = ⊤ then ∑' i, bondKernel ε R i * InsertionMass.pairSum ε g lam R i else InsertionMass.pairSum ε g lam R 0 := by
  have hε := InsertionMass.range hp
  have hR1 := hr.trans hR.1
  have hR0 := one_pos.trans_le hR1
  have hχ := H.chi R hR
  have hu := tsum_pairJet_two hp isInsertion_unit decays_unit hR0 hχ
  rw [tsum_unit] at hu
  split_ifs with hg
  · subst hg
    have hB : IsInsertion (bondKernel ε R) := ⟨InsertionMass.bondKernel_nonneg hε hR0, (InsertionMass.isInteractionKernel_bondKernel hε hR0).1, (InsertionMass.isInteractionKernel_bondKernel hε hR0).2.2⟩
    rw [InsertionMass.pairSum_zero_ising hp hR0 hχ] at hu
    have hμ := lawFam_below hε hr H hR.2
    have hz : IsSource 0 := ⟨0, fun y => by simp⟩
    have hF (g' : ℝ≥0∞) : FastFam (Set.Icc r R) fun t => massKernel ε g' t := fastFam_massKernel (εs := fun _ => ε) (gs := fun _ => g') (Rs := id) R (fun _ _ => hε) fun t (ht : t ∈ Set.Icc r R) => ⟨hr.trans ht.1, ht.2⟩
    have hs (g' : ℝ≥0∞) (x : Site) := summable_pairTerm hμ (hF g') (r := R) ⟨hR.1, le_rfl⟩ (n := 2) one_le_two hz (q := deltas ![0, x]) (finite_deltas _)
    have hs1 (x : Site) := hs ⊤ x
    have hs0 (x : Site) := hs 0 x
    have e1 : massKernel ε ⊤ R = interactionKernel ε 0 (cutKernel ε R) := ite_eq_left rfl
    have e0 : massKernel ε 0 R = Pi.single 0 1 := ite_eq_right ENNReal.zero_ne_top
    simp only [e1] at hs1
    simp only [e0] at hs0
    obtain ⟨p, hp0⟩ : ∃ p, p = interactionKernel ε 0 (cutKernel ε R) 0 := ⟨_, rfl⟩
    have e (x : Site) : pairJet (massKernel ε ⊤ R) (cutLaw ε ⊤ lam R) 2 0 ![Pi.single 0 1, Pi.single x 1] =
        pairJet (bondKernel ε R) (cutLaw ε ⊤ lam R) 2 0 ![Pi.single 0 1, Pi.single x 1] + p * pairJet (Pi.single 0 1) (cutLaw ε ⊤ lam R) 2 0 ![Pi.single 0 1, Pi.single x 1] := by
      have h1 (y : Site × Site) : pairTerm (bondKernel ε R) (cutLaw ε ⊤ lam R) y 2 0 (deltas ![0, x]) =
          pairTerm (interactionKernel ε 0 (cutKernel ε R)) (cutLaw ε ⊤ lam R) y 2 0 (deltas ![0, x]) - p * pairTerm (Pi.single 0 1) (cutLaw ε ⊤ lam R) y 2 0 (deltas ![0, x]) := by
        simp only [pairTerm]
        by_cases hy : y.1 - y.2 = 0
        · rw [hy, Pi.single_eq_same, ← hp0, bondKernel, ite_eq_left rfl]
          ring
        · rw [Pi.single_eq_of_ne hy, bondKernel_eq_interactionKernel ε 0 R hy]
          ring
      rw [e1, deltas_two, pairJet, pairJet, pairJet, tsum_congr h1, (hs1 x).tsum_sub ((hs0 x).mul_left p), tsum_mul_left]
      ring
    have hs2 := summable_mass_two hp hr H hR
    have hs3 : Summable fun x : Site => pairJet (Pi.single 0 1) (cutLaw ε ⊤ lam R) 2 0 ![Pi.single 0 1, Pi.single x 1] := by
      obtain ⟨C', hC'⟩ := rapid_pairJet hμ (hF 0) 2 one_le_two 4
      have h5 := summable_second (hC' R ⟨hR.1, le_rfl⟩)
      simpa only [e0] using h5
    have hs4 : Summable fun x : Site => pairJet (bondKernel ε R) (cutLaw ε ⊤ lam R) 2 0 ![Pi.single 0 1, Pi.single x 1] :=
      (hs2.sub (hs3.mul_left p)).congr fun x => by rw [e x]; ring
    rw [tsum_congr e, hs4.tsum_add (hs3.mul_left p), tsum_mul_left, hu, mul_zero, add_zero, tsum_pairJet_two hp hB (decays_bond hε hR1) hR0 hχ]
  · have e0 : massKernel ε g R = Pi.single 0 1 := ite_eq_right hg
    rw [e0, hu]

private theorem mass_two (x : Site) : massJet ε g lam R 2 0 ![Pi.single 0 1, Pi.single x 1] =
    massA g lam * pairJet (massKernel ε g R) (cutLaw ε g lam R) 2 0 ![Pi.single 0 1, Pi.single x 1] + 2 * massB g lam * twoPoint (cutLaw ε g lam R 0) x := by
  have hε := InsertionMass.range hp
  have hR1 := hr.trans hR.1
  have hz : IsSource 0 := ⟨0, fun y => by simp⟩
  have hq : ∀ i, ((![Pi.single 0 1, Pi.single x 1] : Fin 2 → Field) i).support.Finite := by
    rw [deltas_two]
    exact finite_deltas _
  rw [massJet_eq hε hp.2.2 hR1 (H.chi R hR) hz one_le_two hq, eulerJet_eq, ← logJet_two hε hp.2.2 (one_pos.trans_le hR1) (H.chi R hR) x]
  simp only [Pi.zero_apply, zero_mul, tsum_zero, Nat.cast_ofNat]
  ring

theorem summable_massJet_two : Summable fun x : Site => massJet ε g lam R 2 0 ![Pi.single 0 1, Pi.single x 1] := by
  have h1 := (CubeSet.hasSum_twoPoint (InsertionMass.range hp) hp.2.2 (one_pos.trans_le (hr.trans hR.1)) (H.chi R hR)).summable
  exact (((summable_mass_two hp hr H hR).mul_left _).add (h1.mul_left _)).congr fun x => (mass_two hp hr H hR x).symm

/-- `θ_R[-∂_λ log Z_R] = -∂_λ log χ_R`. -/
theorem hasDerivAt_log_chi : HasDerivAt (fun l => Real.log (cutChi ε g l R)) (-jetResponse ε g lam R (massJet ε g lam R)) lam := by
  have hε := InsertionMass.range hp
  have hR0 := one_pos.trans_le (hr.trans hR.1)
  have hχ := H.chi R hR
  have hX := CubeSet.cutChi_pos hε hp.2.2 hR0 hχ
  have h1 := CubeSet.hasSum_twoPoint hε hp.2.2 hR0 hχ
  have e : jetResponse ε g lam R (massJet ε g lam R) = (cutChi ε g lam R)⁻¹ * (massA g lam * (open Classical in if g = ⊤ then ∑' i, bondKernel ε R i * InsertionMass.pairSum ε g lam R i else InsertionMass.pairSum ε g lam R 0) + 2 * massB g lam * cutChi ε g lam R) := by
    rw [jetResponse, tsum_congr (mass_two hp hr H hR), ((summable_mass_two hp hr H hR).mul_left _).tsum_add (h1.summable.mul_left _), tsum_mul_left, tsum_mul_left, h1.tsum_eq, tsum_mass_two hp hr H hR]
  rw [e]
  by_cases hg : g = ⊤
  · subst hg
    have hl : lam < 0 := neg_pos.1 (hp.2.2.2 rfl)
    refine ((InsertionMass.hasDerivAt_ising hε hl hR0 hχ).log hX.ne').congr_deriv ?_
    have := hl.ne
    simp only [massA, massB, ite_true]
    field_simp
    ring
  · refine (((replicaDerivatives ε hε g lam R hp.2.2 hR0 hχ).2.2.2.2.2.1 (lt_top_iff_ne_top.2 hg)).log hX.ne').congr_deriv ?_
    simp only [massA, massB, hg, ite_false, InsertionMass.pairSum]
    ring

end

end Phi44Eps.Proofs.SourceFlow

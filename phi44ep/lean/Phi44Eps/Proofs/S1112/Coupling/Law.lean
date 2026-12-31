module

public import Phi44Eps.Proofs.S1112.Coupling.Chain
public import Phi44Eps.Proofs.S1112.Coupling.Noise
public import Phi44Eps.Proofs.S1112.Coupling.Limit
import Phi44Eps.Proofs.S1112.Coupling.PathExt
import Phi44Eps.Proofs.S1112.Innovation.Main
import Phi44Eps.Proofs.S1112.Innovation.Setting
import Phi44Eps.Proofs.S9.LatticeChain.Field
import Phi44Eps.Proofs.S9.Size.GaussianLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The law of the solution on the lattice

Paper `paper/phi44eps.tex`, lines 3990 and 4008. The limit of the iterates at the length one for a noise `N` with the covariance of the noise on the lattice, times `R^{-β}`, has the law of the observation `h_R` of the critical field, for
every chain of observations (`map_solution`). For the innovation of the chain the iterates converge to the scaled observations, since these solve the equation and have bounded moments; and the limit of the iterates is a measurable
function of the values of the noise at countably many lengths.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

open Phi44Eps.Proofs.LatticeChain Phi44Eps.Proofs.ObsInnovation

variable {ε R : ℝ} {g : ℝ≥0∞}

private theorem limR_eq_of_geom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {X : Ω → ℝ} {Y : ℕ → Ω → ℝ} (hX : Measurable X) (hY : ∀ n, Measurable (Y n)) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (h : ∀ n, nm P 1 (fun ω => ‖X ω - Y n ω‖ₑ) ≤ ENNReal.ofReal (3 / 4) ^ n * A) : ∀ᵐ ω ∂P, limR Y ω = X ω := by
  have hm (n : ℕ) : Measurable fun ω => ‖X ω - Y n ω‖ₑ := (hX.sub (hY n)).enorm
  have h1 : nm P 1 (fun ω => ∑' n, ‖X ω - Y n ω‖ₑ) < ⊤ := by
    refine ((nm_tsum_le le_rfl hm).trans (ENNReal.tsum_le_tsum h)).trans_lt ?_
    have h2 := tsum_geom A 0
    simp only [Nat.zero_add, pow_zero, one_mul] at h2
    rw [h2]
    exact ENNReal.mul_lt_top (by simp) hA.lt_top
  filter_upwards [ae_lt_top_of_nm one_pos (Measurable.tsum hm) h1.ne] with ω hω
  have h3 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h4 : Tendsto (fun n => Y n ω) atTop (𝓝 (X ω)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine h3.congr fun n => ?_
    rw [edist_comm, edist_eq_enorm_sub]
  exact h4.limUnder_eq

private theorem nm_map {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} {S : Ω → T} (hS : Measurable S) {f : T → ℝ≥0∞} (hf : Measurable f) (b : ℝ) : nm (P.map S) b f = nm P b fun ω => f (S ω) := by
  rw [nm, nm, lintegral_map (hf.pow_const b) hS]

/-- The limit of the iterates as a function of the samples of the noise. -/
private noncomputable def sol (ε : ℝ) (g : ℝ≥0∞) (R : ℝ) (z : Idx → ℝ) (x : Site) : ℝ := limR (fun n z => iter (bexp ε) (latB ε g (criticalMass ε g) R) (fun l z => ext z l) n 1 z x) z

private theorem measurable_sol (hl : LatHyp ε g (criticalMass ε g) R) : Measurable (sol ε g R) := by
  have h0 : JM fun l (z : Idx → ℝ) => ext z l := jm_ext measurable_id
  exact Measurable.of_eval fun x => measurable_limR fun n => (JM.iter (dm_latB _ hl) h0 n).pt 1 x

/-- The solution for a noise from its samples. -/
private theorem sol_smp {Ω : Type} [MeasurableSpace Ω] {N : ℝ → Ω → Field} {ω : Ω} (hN : ∀ x, ContinuousOn (fun l => N l ω x) (Ici 1)) (x : Site) :
    sol ε g R (smp fun l => N l ω) x = limR (fun n ω => iter (bexp ε) (latB ε g (criticalMass ε g) R) N n 1 ω x) ω := by
  have h (n : ℕ) := iter_congr (β := bexp ε) (B := latB ε g (criticalMass ε g) R) (N := fun l z => ext z l) (N' := N) (ω := smp fun l => N l ω) (ω' := ω) (fun l hl => funext fun x => ext_smp hN hl x) n 1 le_rfl
  simp only [sol, limR, h]

section Chain

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} {φ : Ω' → Field} {H : ℝ → Ω' → Field} {N : ℝ → Ω → Field}

private theorem gr_pos (hR : 0 < R) (i : Idx) : 0 < gr i.1 i.2.1 * R := mul_pos (one_pos.trans_le (le_max_left _ _)) hR

private theorem smp_measurable (hN : JM N) : Measurable fun ω => smp fun l => N l ω := Measurable.of_eval fun _ => hN.pt _ _

omit [IsProbabilityMeasure P] in
/-- The samples of the scaled innovation have the law of the samples of the noise. -/
private theorem exists_samples (hR : 0 < R) (hN : LatNoise ε R P N) (hZ : IsGaussianNoise (Ioi 0) (fun r r' x y => cutKernel ε (max r r') (x - y)) (innovation ε g H) P') :
    ∃ S : Ω' → Idx → ℝ, Measurable S ∧ (∀ᵐ ω ∂P', S ω = smp (scaleP ε R fun r => innovation ε g H r ω)) ∧ P.map (fun ω => smp fun l => N l ω) = P'.map S := by
  have hP' : IsProbabilityMeasure P' := hZ.gaussian.isProbabilityMeasure
  have g0 := (hZ.gaussian.comp_right fun i : Idx => ((⟨gr i.1 i.2.1 * R, gr_pos hR i⟩, i.2.2) : Ioi (0 : ℝ) × Site)).smul fun i => (gr i.1 i.2.1 * R) ^ bexp ε
  have g1 : IsGaussianProcess (fun (i : Idx) ω => smp (scaleP ε R fun r => innovation ε g H r ω) i) P' := by
    refine g0.congr fun i => .of_forall fun ω => ?_
    simp only [smp, scaleP, smul_eq_mul, Function.comp_apply]
  let S : Ω' → Idx → ℝ := fun ω i => (g1.aemeasurable i).mk _ ω
  have hS : Measurable S := measurable_pi_iff.2 fun i => (g1.aemeasurable i).measurable_mk
  have hSe : ∀ᵐ ω ∂P', ∀ i, smp (scaleP ε R fun r => innovation ε g H r ω) i = S ω i := ae_all_iff.2 fun i => (g1.aemeasurable i).ae_eq_mk
  refine ⟨S, hS, hSe.mono fun ω hω => (funext hω).symm, ?_⟩
  have m0 (i : Idx) : ∫ ω, S ω i ∂P' = 0 := by
    have h1 : ∫ ω, S ω i ∂P' = ∫ ω, (gr i.1 i.2.1 * R) ^ bexp ε * innovation ε g H (gr i.1 i.2.1 * R) ω i.2.2 ∂P' := integral_congr_ae (hSe.mono fun ω hω => (hω i).symm)
    rw [h1, integral_const_mul, hZ.mean_zero _ (gr_pos hR i), mul_zero]
  have m1 (i : Idx) : ∫ ω, smp (fun l => N l ω) i ∂P = 0 := hN.mean _ (le_max_left _ _) _
  refine ObsSize.map_eq_of_covariance (smp_measurable hN.meas) hS (hN.gaussian.comp_right fun i : Idx => ((⟨gr i.1 i.2.1, le_max_left _ _⟩, i.2.2) : Ici (1 : ℝ) × Site))
    (g1.congr fun i => hSe.mono fun ω hω => hω i) m1 m0 fun i j => ?_
  simp only [covariance, m0, m1, sub_zero]
  have h2 := hN.cov (gr i.1 i.2.1) (gr j.1 j.2.1) (le_max_left _ _) (le_max_left _ _) i.2.2 j.2.2
  have h3 := hZ.covariance _ (gr_pos hR i) _ (gr_pos hR j) i.2.2 j.2.2
  simp only [covariance, hZ.mean_zero _ (gr_pos hR i), hZ.mean_zero _ (gr_pos hR j), sub_zero] at h3
  refine h2.trans ?_
  have h4 : ∫ ω, S ω i * S ω j ∂P' = ∫ ω, (gr i.1 i.2.1 * R) ^ bexp ε * (gr j.1 j.2.1 * R) ^ bexp ε * (innovation ε g H (gr i.1 i.2.1 * R) ω i.2.2 * innovation ε g H (gr j.1 j.2.1 * R) ω j.2.2) ∂P' := by
    refine integral_congr_ae (hSe.mono fun ω hω => ?_)
    dsimp only
    rw [← hω i, ← hω j]
    simp only [smp, scaleP]
    ring
  rw [h4, integral_const_mul, h3]

/-- The continuous paths of the scaled process. -/
private theorem scaleP_cont (hR : 0 < R) {h : ℝ → Field} (hh : ∀ x, ContinuousOn (fun r => h r x) (Ioi 0)) (x : Site) : ContinuousOn (fun l => scaleP ε R h l x) (Ici 1) := by
  have h0 : ∀ l ∈ Ici (1 : ℝ), 0 < l * R := fun l hl => mul_pos (one_pos.trans_le hl) hR
  have h1 : ContinuousOn (fun l : ℝ => l * R) (Ici 1) := by fun_prop
  exact (h1.rpow_const fun l hl => .inl (h0 l hl).ne').mul ((hh x).comp h1 h0)

omit [IsProbabilityMeasure P] in
/-- **For the innovation the solution is the observation.** -/
private theorem ae_sol_eq (hl : LatHyp ε g (criticalMass ε g) R) (ch : IsLatticeChain ε g (criticalMass ε g) ⊤ 0 φ H P') (hZ : IsGaussianNoise (Ioi 0) (fun r r' x y => cutKernel ε (max r r') (x - y)) (innovation ε g H) P')
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (hHA : ∀ l, 1 ≤ l → ∀ x, nm P' 1 (fun ω => ‖scaleP ε R (fun r => H r ω) l x‖ₑ) ≤ A) (hN : JM N) {M : ℝ → ℝ≥0∞} (hMt : ∀ b, 1 ≤ b → M b ≠ ⊤) (hM : ∀ b, 1 ≤ b → NmLe P b N (M b))
    (hNc : ∀ ω x, ContinuousOn (fun l => N l ω x) (Ici 1)) {S : Ω' → Idx → ℝ} (hS : Measurable S) (hSe : ∀ᵐ ω ∂P', S ω = smp (scaleP ε R fun r => innovation ε g H r ω)) (hlaw : P.map (fun ω => smp fun l => N l ω) = P'.map S) :
    ∀ᵐ ω ∂P', ∀ x, sol ε g R (S ω) x = R ^ bexp ε * H R ω x := by
  have hP' := ch.isProbabilityMeasure
  have hR : 0 < R := one_pos.trans_le hl.one_le
  -- the noise and the observations as jointly measurable processes
  have hNJ : JM fun l ω => ext (S ω) l := jm_ext hS
  have hXm : Measurable fun ω => smp (scaleP ε R fun r => H r ω) := Measurable.of_eval fun i => ((measurable_pi_apply i.2.2).comp (measurable_obs ch (gr_pos hR i))).const_mul _
  have hXJ : JM fun l ω => ext (smp (scaleP ε R fun r => H r ω)) l := jm_ext hXm
  obtain ⟨E, -, hE, hEg⟩ := exists_goodEvent hl.small' hl.param ch
  have hXe : ∀ᵐ ω ∂P', ∀ l, 1 ≤ l → ext (smp (scaleP ε R fun r => H r ω)) l = scaleP ε R (fun r => H r ω) l := by
    filter_upwards [hE] with ω hω l h1
    exact funext fun x => ext_smp (scaleP_cont hR (hEg ω hω).2.1) h1 x
  have hNe : ∀ᵐ ω ∂P', ∀ l, 1 ≤ l → ext (S ω) l = scaleP ε R (fun r => innovation ε g H r ω) l := by
    filter_upwards [hSe, hZ.continuous] with ω h1 h2 l h3
    rw [h1]
    exact funext fun x => ext_smp (scaleP_cont hR h2) h3 x
  -- the moments of the noise
  have hNM (b : ℝ) (hb : 1 ≤ b) : NmLe P' b (fun l ω => ext (S ω) l) (M b) := fun l h1 x => by
    have hf : Measurable fun z : Idx → ℝ => ‖ext z l x‖ₑ := ((jm_ext measurable_id).pt l x).enorm
    have h2 := nm_map (P := P') hS hf b
    rw [← hlaw, nm_map (smp_measurable hN) hf b] at h2
    refine h2.symm.trans_le ?_
    simp only [ext_smp (hNc _) h1]
    exact hM b hb l h1 x
  have hXA : NmLe P' 1 (fun l ω => ext (smp (scaleP ε R fun r => H r ω)) l) A := fun l h1 x =>
    (nm_congr_ae (hXe.mono fun ω hω => by dsimp only; rw [hω l h1])).trans_le (hHA l h1 x)
  have hXg : Good P' linearSources fun l ω => ext (smp (scaleP ε R fun r => H r ω)) l := fun l h1 => by
    filter_upwards [hXe, ae_obs_mem hl.small' hl.param ch (mul_pos (one_pos.trans_le h1) hR)] with ω hω h2
    rw [hω l h1]
    exact smul_mem_linearSources h2 _
  have hst : ∀ l, 1 ≤ l → ∀ x, ∀ᵐ ω ∂P', ext (smp (scaleP ε R fun r => H r ω)) l x =
      step (bexp ε) (latB ε g (criticalMass ε g) R) (fun l ω => ext (S ω) l) (fun l ω => ext (smp (scaleP ε R fun r => H r ω)) l) l ω x := fun l h1 x => by
    filter_upwards [hXe, hNe, ae_scaled_eq hl.small' hl.param ch hR] with ω h2 h3 h4
    rw [step_congr (N' := fun l ω => scaleP ε R (fun r => innovation ε g H r ω) l) (X' := fun l ω => scaleP ε R (fun r => H r ω) l) (ω' := ω) h3 h2 h1, h2 l h1, step]
    exact h4 l h1 x
  have key := (drift_lat (P := P') hl).nm_sub_iter_le (bexp_pos hl.small.1) (kap_div_le hl.small) hNJ (keeps_lat hl hNJ hMt hNM) hMt hNM le_rfl hXJ hXg hXA hst
  refine ae_all_iff.2 fun x => ?_
  have h5 := limR_eq_of_geom (P := P') (X := fun ω => ext (smp (scaleP ε R fun r => H r ω)) 1 x) (Y := fun n ω => iter (bexp ε) (latB ε g (criticalMass ε g) R) (fun l ω => ext (S ω) l) n 1 ω x)
    (hXJ.pt 1 x) (fun n => (JM.iter (dm_latB _ hl) hNJ n).pt 1 x) hA fun n => key n 1 le_rfl x
  filter_upwards [h5, hXe] with ω h6 h7
  have h8 (n : ℕ) := iter_congr (β := bexp ε) (B := latB ε g (criticalMass ε g) R) (N := fun l z => ext z l) (N' := fun l ω => ext (S ω) l) (ω := S ω) (ω' := ω) (fun l _ => rfl) n 1 le_rfl
  rw [h7 1 le_rfl] at h6
  simp only [limR] at h6
  simp only [sol, limR, h8]
  rw [h6, scaleP, one_mul]

omit [IsProbabilityMeasure P] in
/-- **The law of the solution on the lattice.** -/
theorem map_solution (hl : LatHyp ε g (criticalMass ε g) R) (ch : IsLatticeChain ε g (criticalMass ε g) ⊤ 0 φ H P')
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (hHA : ∀ l, 1 ≤ l → ∀ x, nm P' 1 (fun ω => ‖scaleP ε R (fun r => H r ω) l x‖ₑ) ≤ A) (hN : LatNoise ε R P N) {M : ℝ → ℝ≥0∞} (hMt : ∀ b, 1 ≤ b → M b ≠ ⊤) (hM : ∀ b, 1 ≤ b → NmLe P b N (M b))
    (hZ : IsGaussianNoise (Ioi 0) (fun r r' x y => cutKernel ε (max r r') (x - y)) (innovation ε g H) P') :
    P.map (fun ω x => (R ^ bexp ε)⁻¹ * limR (fun n ω => iter (bexp ε) (latB ε g (criticalMass ε g) R) N n 1 ω x) ω) = P'.map (H R) := by
  have hR : 0 < R := one_pos.trans_le hl.one_le
  obtain ⟨S, hS, hSe, hlaw⟩ := exists_samples hR hN hZ
  have h1 := ae_sol_eq hl ch hZ hA hHA hN.meas hMt hM hN.cont hS hSe hlaw
  have hF : Measurable fun z : Idx → ℝ => fun x : Site => (R ^ bexp ε)⁻¹ * sol ε g R z x := Measurable.of_eval fun x => ((measurable_pi_apply x).comp (measurable_sol hl)).const_mul _
  have e1 : (fun ω x => (R ^ bexp ε)⁻¹ * limR (fun n ω => iter (bexp ε) (latB ε g (criticalMass ε g) R) N n 1 ω x) ω) = (fun z : Idx → ℝ => fun x : Site => (R ^ bexp ε)⁻¹ * sol ε g R z x) ∘ fun ω => smp fun l => N l ω := by
    funext ω x
    rw [Function.comp_apply, sol_smp (hN.cont ω)]
  have e2 : H R =ᵐ[P'] (fun z : Idx → ℝ => fun x : Site => (R ^ bexp ε)⁻¹ * sol ε g R z x) ∘ S := by
    filter_upwards [h1] with ω hω
    funext x
    rw [Function.comp_apply, hω x, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hR _).ne']
  rw [e1, Measure.map_congr e2, ← Measure.map_map hF (smp_measurable hN.meas), ← Measure.map_map hF hS, hlaw]

end Chain

end Phi44Eps.Proofs.ObsCoupling

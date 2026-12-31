module

public import SigmaModel.Proofs.Exp.WeightFactor.ExponentActual
import SigmaModel.Proofs.Exp.MarkedValue.Factor
import SigmaModel.Proofs.Exp.MarkedValue.Normalization
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport

/-! # Absolute compulsory value bounds on any fixed region (L7073–L7078, L7087–L7092). -/

public section

namespace SigmaModel.WeightFactor.PairParameters

open Classical

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (p : PairParameters n G G')

/-- The uniform assigned-energy chart also gives a value bound on the clipped branch. -/
theorem assignedActual_bound (h : p.Angles) {K : ℝ} (hK : p.Budget K) :
    ∃ M ≥ 0, ∀ (d : p.Data) (V : Config G' n) (q : Config G n) (choice : G' → Option Lattice),
      |d.X.assigned ⟨p.region,p.marks,V,q⟩ choice| ≤ M ∧
      |d.Y.assigned ⟨p.region,p.marks,V,q⟩ choice| ≤ M := by
  have H : EnergyPairInputs (r := 0) (d := (ChartPair.t : ChartPair p.ref 0 K p.w → ℝ))
      (fun c => c.energy p.region c.choice (decide (hasOutput p.marks)))
      (fun c => c.energy' p.region c.choice (decide (hasOutput p.marks))) := by
    by_cases hm : hasOutput p.marks
    · simpa only [decide_eq_true hm] using ChartPair.clipped_energy_inputs
        (X₀ := p.ref) p.region ChartPair.choice (zero_le_one.trans hK.one) h.w.le
    · simpa only [decide_eq_false hm] using ChartPair.energy_inputs (r := 0)
        (X₀ := p.ref) (j := 0) p.region ChartPair.choice (zero_le_one.trans hK.one) h.w.le
  obtain ⟨M,L,hM,hL,H'⟩ := RegularChart.assigned_uniform (u := p.u) (Kc := p.Kc)
    (Ag := p.Cl.A) (zero_le_one.trans hK.one) h.u h.w h.ratio h.small h.Kc (by omega) (by omega) H
  refine ⟨M,hM,fun d V q choice => ?_⟩
  let c := d.chart (p := p) hK V q choice (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
  have h₁ := (H' c).1.norm_le 0 le_rfl
  have h₂ := (H' c).2.1.norm_le 0 le_rfl
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h₁ h₂
  change |d.X.assigned ⟨p.region,p.marks,rotateSpins _ 0 V,q⟩ choice| ≤ M at h₁
  change |d.Y.assigned ⟨p.region,p.marks,rotateSpins _ 0 V,q⟩ choice| ≤ M at h₂
  simpa only [IntegralBase.rotate_zero] using And.intro h₁ h₂

private theorem reference_member (X : StepData) (x : Lattice) :
    x ∈ planeBall x (3*X.range+3) := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩
  · intro i
    change x i - (⌈(3:ℝ)*X.range+3⌉₊ : ℤ) ≤ x i
    omega
  · intro i
    change x i ≤ x i + (⌈(3:ℝ)*X.range+3⌉₊ : ℤ)
    omega
  · simp [euclNorm]
    positivity

/-- Absolute normalization values do not require a tested output pattern. -/
theorem normValue (X : StepOn ℝ n G G') (B : Finset G') (m : Finset (Mark G G'))
    {K D : ℝ} (hn : 1 ≤ n) (hK : 1 ≤ K) (hd : IsSiteDist X.T.dist D)
    (hd' : IsSiteDist Periods.plane.dist D)
    (hP : IsWindowPrecision X.prec X.T.dist K⁻¹ K K⁻¹ X.range)
    (hP' : IsWindowPrecision ((X.cutO.fold Periods.plane Periods.plane).gram
      Periods.plane.step X.S.c₀) Periods.plane.dist K⁻¹ K K⁻¹ X.range) :
    (∀ x : G, |X.nuFree n (X.T.lift x)| ≤ n*K) ∧
    ∀ x ∈ X.free B m, |X.nu B m x| ≤ n*K := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 ≤ ((n:ℝ)-1)/2 := by linarith
  have hc' : ((n:ℝ)-1)/2 ≤ n := by linarith
  have h (v : ℝ) (hv : |v| ≤ K) : |((n:ℝ)-1)/2*v| ≤ n*K := by
    rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_mul hc' hv (abs_nonneg _) (Nat.cast_nonneg _)
  exact ⟨fun x => h _ (MarkedValue.window_log_bound hK hd' hP' (Nat.cast_nonneg _)
    (reference_member X.toStepData _)),fun x hx => h _ (MarkedValue.window_log_bound hK hd hP
      (Nat.cast_nonneg _) hx)⟩

/-- Fixed-region compulsory values stay uniformly bounded even when the marked-output tests fail. -/
theorem marked_actual_value (hn : 1 ≤ n) (h : p.Angles) {K : ℝ} (hK : p.Budget K)
    (hSmall : p.Kc*p.u ≤ 1/4) :
    ∃ M ≥ 0, ∀ (d : p.Data) (V : Config G' n) (q : Config G n)
      (act : Finset (EdgeOf G)) (choice : G' → Option Lattice),
      (∀ y k, choice y = some k → k ∈ d.X.g.block) →
      IsWindowPrecision ((d.X.cutO.fold Periods.plane Periods.plane).gram
        Periods.plane.step d.X.S.c₀) Periods.plane.dist p.precK⁻¹ p.precK p.precK⁻¹ d.X.range →
      IsWindowPrecision ((d.Y.cutO.fold Periods.plane Periods.plane).gram
        Periods.plane.step d.Y.S.c₀) Periods.plane.dist p.precK⁻¹ p.precK p.precK⁻¹ d.Y.range →
      |d.X.marked ⟨p.region,p.marks,V,q⟩ act choice| ≤ M ∧
      |d.Y.marked ⟨p.region,p.marks,V,q⟩ act choice| ≤ M := by
  obtain ⟨M,hM,hAssigned⟩ := p.assignedActual_bound h hK
  let B := MarkedValue.volumeConst n*(1+K)
  let N := (n:ℝ)*p.precK
  let J : ℝ := (p.ref.fixed p.region p.marks).card+(p.ref.free p.region p.marks).card
  let bound := Real.exp (K*M+(B+3*N+1)*J)
  have hB : 0 ≤ B := mul_nonneg (MarkedValue.volumeConst_pos n).le (by linarith [hK.one])
  have hN : 0 ≤ N := by dsimp [N]; positivity [p.precK_one]
  refine ⟨bound,(Real.exp_pos _).le,fun d V q act choice hc hPlane hPlane' => ?_⟩
  let s : StepState n G G' := ⟨p.region,p.marks,V,q⟩
  have hY := d.geometry' (p := p)
  have hb : d.Y.b = d.X.b := by rw [d.common.same]
  have hXb := d.regular.strength.2.trans hK.strength
  have hXb₀ := zero_lt_one.trans_le d.strength
  have hlog : Real.log d.X.b ≤ K+2 := by
    have hh := Real.log_le_sub_one_of_pos hXb₀
    linarith
  obtain ⟨D,hD,hd⟩ := TorusSiteDist.proof
  have hnormX := normValue d.X p.region p.marks hn p.precK_one (hd G d.X.T)
    (hd Lattice Periods.plane) d.precision hPlane
  have hnormY := normValue d.Y p.region p.marks hn p.precK_one (hd G d.Y.T)
    (hd Lattice Periods.plane) d.precision' hPlane'
  have hU : 0 < d.X.Kc*d.X.u := by
    rw [d.regular.scaleK,d.regular.scaleU.1]
    exact mul_pos (zero_lt_one.trans_le h.Kc) h.u
  have hU' : d.X.Kc*d.X.u ≤ 1/4 := by rw [d.regular.scaleK,d.regular.scaleU.1]; exact hSmall
  have hUY : d.Y.Kc*d.Y.u = d.X.Kc*d.X.u := by rw [d.common.same]
  have hG : d.X.g.IsRegular p.Cl.A := by
    obtain ⟨_,_,_,_,hO,_⟩ := d.regular.kernels
    exact hO.grid
  have hG' : d.Y.g.IsRegular p.Cl.A := by
    obtain ⟨_,_,_,_,hO,_⟩ := d.regular'.kernels
    exact hO.grid
  have hf (Z : StepOn ℝ n G G') (hZ : RegionalAgreement Z p.ref) :
      ((Z.fixed s.B s.m).card:ℝ) ≤ J := by simp [s,hZ.fixed,J]
  have hfree (Z : StepOn ℝ n G G') (hZ : RegionalAgreement Z p.ref) (t : ℝ) :
      (((Z.free s.B s.m).filter fun x => Z.Near s.m t (Z.T.sitePlace x)).card:ℝ) ≤ J := by
    refine (by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ ((Z.free s.B s.m).card:ℝ)).trans ?_
    simp [s,hZ.free,J]
  have hvol := MarkedValue.log_gaussVol_bound hn d.strength (zero_le_one.trans hK.one) hlog
  have hvol' : -Real.log (gaussVol n d.Y.b) ≤ B := by rw [hb]; exact hvol
  have hchoice : ∀ y k, choice y = some k → k ∈ d.Y.g.block := by
    rw [d.common.same]; exact hc
  have HX := MarkedValue.factor_bound (s := s) (act := act) hG hc hU hU' hXb₀ (by omega)
    hB hN hvol hnormX.1 hnormX.2 (hf _ d.geometry) (hfree _ d.geometry 4)
    (hfree _ d.geometry 14)
  have HY := MarkedValue.factor_bound (s := s) (act := act) hG' hchoice
    (hUY.symm ▸ hU) (hUY.symm ▸ hU') (hb.symm ▸ hXb₀) (by omega)
    hB hN hvol' hnormY.1 hnormY.2 (hf _ hY) (hfree _ hY 4) (hfree _ hY 14)
  have hA := hAssigned d V q choice
  refine ⟨HX.trans (Real.exp_le_exp.mpr ?_),HY.trans (Real.exp_le_exp.mpr ?_)⟩
  · have hb' : -d.X.b*d.X.assigned s choice ≤ K*M :=
      calc
        _ ≤ d.X.b*M := by
          rw [neg_mul,← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _ |>.trans hA.1) hXb₀.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hXb hM
    linarith only [hb']
  · have hb' : -d.Y.b*d.Y.assigned s choice ≤ K*M := by
      rw [hb,neg_mul,← mul_neg]
      exact (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hA.2) hXb₀.le).trans
        (mul_le_mul_of_nonneg_right hXb hM)
    linarith only [hb']

end SigmaModel.WeightFactor.PairParameters


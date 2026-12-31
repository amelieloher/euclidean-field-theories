module

public import SigmaModel.Proofs.Cal.Trace.Moments
public import SigmaModel.Proofs.Cal.Trace.Line
public import SigmaModel.Proofs.Cal.Trace.Alignment

/-!
# Test bounds used by CalTrace, P2:L5153–5157

The same fourth-moment envelope bounds a tensor and its scalar readouts.
-/

public section

namespace SigmaModel.CalTrace

open MeasureTheory ProbabilityTheory Compact Stiff Cal Bg
open scoped ENNReal NNReal

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}
  {l : ℕ}

/-- The microscopic instance of the posterior agreement bound. -/
@[expose] def MicroAgreement (E : Reference D true) (r : Rules) (C c : ℝ) (P : ℕ) : Prop :=
  ∀ (k : Fin (s.J+1)), letI := s.levelNeZero hs true k
  ∀ (A : Finset (s.LevelSite true k)), A.Nonempty →
  ∀ f : Level s true 0 → ℝ,
    LocalTest hs true k A none f → FourthBound r E false k none f →
  ∀ V V', V ∈ levelSupport D r.t true k → V' ∈ levelSupport D r.t true k →
  ∀ radius : ℕ, Set.EqOn V V' (Compact.neighbourhood A radius) →
    |(∫ z, f z.q ∂E.givenV k V) - ∫ z, f z.q ∂E.givenV k V'| ≤
      C * (D.b k.val)^P * (1+(A.card : ℝ))^P * Real.exp (-c*radius)

/-- The microscopic instance of the posterior covariance bound. -/
@[expose] def MicroCovariance (E : Reference D true) (r : Rules) (C c : ℝ) (P : ℕ) : Prop :=
  ∀ (k : Fin (s.J+1)), letI := s.levelNeZero hs true k
  ∀ (A B : Finset (s.LevelSite true k)), A.Nonempty → B.Nonempty →
  ∀ f g : Level s true 0 → ℝ,
    LocalTest hs true k A none f → LocalTest hs true k B none g →
    FourthBound r E false k none f → FourthBound r E false k none g →
  ∀ V ∈ levelSupport D r.t true k,
    |(∫ z, f z.q * g z.q ∂E.givenV k V) -
      (∫ z, f z.q ∂E.givenV k V)*(∫ z, g z.q ∂E.givenV k V)| ≤
      C * (D.b k.val)^P * (1+(A.card : ℝ)+B.card)^P *
        Real.exp (-c*Hist.setDistance A B)

theorem fourth_free {k : Fin (s.J+1)} {f : Level s true 0 → ℝ} {K : ℝ}
    (hK : 0 < K)
    (h : ∀ V ∈ levelSupport D r.t true k,
      MemLp (fun z => f z.q) 4 (E.givenV k V) ∧
        euclidLp (E.givenV k V) 4 (fun z => f z.q) ≤ K) :
    FourthBound r E false k none (fun q => K⁻¹ * f q) := by
  intro V hV
  obtain ⟨hm, hb⟩ := h V hV
  refine ⟨hm.const_mul _, ?_⟩
  change euclidLp (E.givenV k V) 4 (fun z => K⁻¹ * f z.q) ≤ 1
  rw [GaussianFreeEnergy.euclidLp_const_mul', abs_of_nonneg (inv_nonneg.mpr hK.le)]
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hK.le)).trans_eq (inv_mul_cancel₀ hK.ne')

/-- A uniform fourth moment controls both the conditional vector mean and
the normalized scalar experiments used to compare two means. -/
theorem tensor_agreement (hE : E.Valid r) {i k : Fin (s.J+1)} (hik : i ≤ k)
    (x : s.LevelSite true i) {f : Amb s.n → Tensor s.n l} (hf : Continuous f)
    {K C c : ℝ} {P : ℕ} (hK : 0 < K) (hA : MicroAgreement E r C c P)
    (hmom : ∀ V ∈ levelSupport D r.t true k,
      MemLp (fun z => f (readout D i x z.q)) 4 (E.givenV k V) ∧
        euclidLp (E.givenV k V) 4 (fun z => f (readout D i x z.q)) ≤ K) :
    let := s.levelNeZero hs true k
    let y := Cal.ancestor s true i k x
    let F : Level s true k → Tensor s.n l := fun V => ∫ z, f (readout D i x z.q) ∂E.givenV k V
    (∀ V ∈ levelSupport D r.t true k, ‖F V‖ ≤ K) ∧
    ∀ V V', V ∈ levelSupport D r.t true k → V' ∈ levelSupport D r.t true k →
      ∀ radius : ℕ, Set.EqOn V V' (Compact.neighbourhood {y} radius) →
      ‖F V - F V'‖ ≤ K * (s.n : ℝ)^l *
        (C * (D.b k.val)^P * 2^P * Real.exp (-c*radius)) := by
  dsimp only
  constructor
  · intro V hV
    have := CalScalarBump.givenV_prob hE k V
    obtain ⟨hm, hb⟩ := hmom V hV
    refine (GradResponseMean.norm_integral_le_euclidLp (hm.mono_exponent (by norm_num))).trans ?_
    refine (ENNReal.toReal_mono hm.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 4))).trans hb
  · intro V V' hV hV' radius hag
    let := s.levelNeZero hs true k
    let y := Cal.ancestor s true i k x
    let F (V : Level s true k) : Tensor s.n l := ∫ z, f (readout D i x z.q) ∂E.givenV k V
    let J := C * (D.b k.val)^P * 2^P * Real.exp (-c*radius)
    have hi (W : Level s true k) (hW : W ∈ levelSupport D r.t true k) :
        Integrable (fun z => f (readout D i x z.q)) (E.givenV k W) := by
      have := CalScalarBump.givenV_prob hE k W
      exact (hmom W hW).1.integrable (by norm_num)
    have hcoord (j : Fin l → Fin s.n) : |(F V - F V') j| ≤ K * J := by
      let L : Tensor s.n l →L[ℝ] ℝ := EuclideanSpace.proj j
      let g : Level s true 0 → ℝ := fun q => L (f (readout D i x q))
      have hg : LocalTest hs true k {y} none g :=
        localTest_readout hik (Finset.mem_singleton_self _) (L.continuous.comp hf).measurable
      have hb : FourthBound r E false k none (fun q => K⁻¹ * g q) := by
        apply fourth_free hK
        intro W hW
        obtain ⟨hm, hL⟩ := hmom W hW
        have hm' : AEStronglyMeasurable (fun z : Run s true => g z.q) (E.givenV k W) :=
          ((hg.1.comp measurable_fst.fst).aestronglyMeasurable)
        have hle := moment_of_majorant hm' hm.norm (fun z => PiLp.norm_apply_le
          (f (readout D i x z.q)) j)
        exact ⟨hle.1, hle.2.trans (by simpa [euclidLp, eLpNorm_norm _ hm.aestronglyMeasurable]
          using hL)⟩
      have hg' : LocalTest hs true k {y} none (fun q => K⁻¹ * g q) :=
        ⟨hg.1.const_mul _, fun q q' h => congrArg (fun a : ℝ => K⁻¹ * a) (hg.2 q q' h)⟩
      have h1 := hA k {y} (Finset.singleton_nonempty _) _ hg' hb V V' hV hV' radius hag
      simp only [Finset.card_singleton, Nat.cast_one, integral_const_mul,
        ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hK.le)] at h1
      have he (W : Level s true k) (hW : W ∈ levelSupport D r.t true k) :
          ∫ z, g z.q ∂E.givenV k W = L (F W) := L.integral_comp_comm (hi W hW)
      rw [he V hV, he V' hV', ← map_sub] at h1
      rw [show (1 : ℝ)+1 = 2 by norm_num] at h1
      change K⁻¹ * |(F V - F V') j| ≤ J at h1
      rwa [inv_mul_eq_div, div_le_iff₀ hK, mul_comm] at h1
    let T := F V - F V'
    have hre := (EuclideanSpace.basisFun (Fin l → Fin s.n) ℝ).sum_repr T
    change ‖T‖ ≤ _
    rw [← hre]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin l → Fin s.n, K * J := Finset.sum_le_sum fun j _ => by
        rw [norm_smul, (EuclideanSpace.basisFun _ ℝ).orthonormal.1, mul_one,
          EuclideanSpace.basisFun_repr, Real.norm_eq_abs]
        exact hcoord j
      _ = _ := by simp [J]; ring

section

variable {n : ℕ} {P₀ : SpinTensor n l →L[ℝ] SpinTensor n l} {c₀ : ℝ}

/-- The difference test after matching the harmonic at an aligned start. -/
@[expose] def matchedTensor (P₀ : SpinTensor n l →L[ℝ] SpinTensor n l)
    (c₀ : ℝ) (m : ℕ) (ρ : ℝ) (u : Amb n) : SpinTensor n l :=
  radialTensor P₀ c₀ m u - ρ • radialTensor P₀ c₀ 0 u

theorem continuous_matchedTensor {m : ℕ} {ρ : ℝ} :
    Continuous (matchedTensor P₀ c₀ m ρ) :=
  (continuous_radialTensor m).sub ((continuous_radialTensor 0).const_smul ρ)

theorem matchedTensor_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → Amb n} {p : ℝ≥0} (hp : 1 ≤ p) {d m : ℕ}
    (hd : 0 < d) (hmd : m+l ≤ d) {ρ K : ℝ} (hρ : |ρ| ≤ 3)
    (hu : MemLp u (↑(p*d) : ℝ≥0∞) μ) (hK : euclidLp μ (p*d) u ≤ K) :
    MemLp (fun z => matchedTensor P₀ c₀ m ρ (u z)) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => matchedTensor P₀ c₀ m ρ (u z)) ≤
        (4 * (|c₀| * ‖P₀‖)) * (1+K)^d := by
  let C := |c₀| * ‖P₀‖
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  obtain ⟨hm, hb⟩ := norm_envelope_moment hd hp hu hK
  have hbound (z : Ω) : ‖matchedTensor P₀ c₀ m ρ (u z)‖ ≤ 4*C * (1+‖u z‖)^d := by
    have hpow (k : ℕ) (hk : k ≤ d) :
        ‖u z‖^k ≤ (1 + ‖u z‖)^d :=
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg (u z)]) hk)
    have h1 := (norm_radialTensor_le (P := P₀) (c := c₀) m (u z)).trans
      (mul_le_mul_of_nonneg_left (hpow _ hmd) hC)
    have h2 := (norm_radialTensor_le (P := P₀) (c := c₀) 0 (u z)).trans
      (mul_le_mul_of_nonneg_left (hpow _ (by omega)) hC)
    unfold matchedTensor
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ C * (1+‖u z‖)^d + 3 * (C * (1+‖u z‖)^d) :=
        add_le_add h1 (mul_le_mul hρ h2 (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  have hf : AEStronglyMeasurable (fun z => matchedTensor P₀ c₀ m ρ (u z)) μ :=
    continuous_matchedTensor.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hb' := moment_of_majorant hf (hm.const_mul (4*C)) hbound
  refine ⟨hb'.1, hb'.2.trans ?_⟩
  rw [GaussianFreeEnergy.euclidLp_const_mul', abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end

variable {P₀ : SpinTensor s.n l →L[ℝ] SpinTensor s.n l} {c₀ : ℝ}

theorem matchedTensor_integral (hE : E.Valid r) {i k : Fin (s.J+1)} (x : s.LevelSite true i)
    (m : ℕ) (ρ : ℝ) (V : Level s true k) :
    (∫ z, matchedTensor P₀ c₀ m ρ (readout D i x z.q) ∂E.givenV k V) =
      radialMean E P₀ c₀ m i k x V - ρ • radialMean E P₀ c₀ 0 i k x V := by
  have := CalScalarBump.givenV_prob hE k V
  have hi (m' : ℕ) :
      Integrable (fun z => radialTensor P₀ c₀ m' (readout D i x z.q)) (E.givenV k V) :=
    integrable_micro ((continuous_radialTensor m').comp (continuous_readout i x)) _
  unfold matchedTensor radialMean
  rw [integral_sub (hi m) ((hi 0).fun_smul ρ), integral_smul]

theorem matchedTensor_testBounds (hr : r.Valid) (hE : E.Valid r)
    (hsupp : CalScalarBump.StepSupport E r) (hP : IsSpinHarmonic P₀ c₀)
    {i w : Fin (s.J+1)} (x : s.LevelSite true i) (m : ℕ) (ρ : ℝ)
    {K C c Q : ℝ} {A : ℕ} (hK : 0 < K) (hC : 0 < C) (hQ : 0 < Q)
    (hA : MicroAgreement E r C c A)
    (hscale : ∀ k : Fin (s.J+1), i ≤ k → k ≤ w → 0 ≤ D.b k.val ∧ D.b k.val ≤ Q * D.b i.val)
    (hmom : ∀ k : Fin (s.J+1), i ≤ k → k ≤ w → ∀ V ∈ levelSupport D r.t true k,
      MemLp (fun z => matchedTensor P₀ c₀ m ρ (readout D i x z.q)) 4 (E.givenV k V) ∧
        euclidLp (E.givenV k V) 4 (fun z => matchedTensor P₀ c₀ m ρ (readout D i x z.q)) ≤ K) :
    TestBounds D r l i w K (K * (s.n : ℝ)^l * (C * Q^A * 2^A)) c A
      (alongLine E i x (matchedTensor P₀ c₀ m ρ ∘ readout D i x)) := by
  intro k hik hkw
  let := s.levelNeZero hs true k
  intro y
  have hag := tensor_agreement hE hik x continuous_matchedTensor hK hA (hmom k hik hkw)
  refine ⟨alongLine_measurable i k x y
    (continuous_matchedTensor.comp (continuous_readout i x)), ?_, ?_⟩
  · intro V hV
    by_cases hy : y = Cal.ancestor s true i k x
    · simp only [alongLine, ite_eq_left hy, Function.comp_apply]
      refine ⟨hag.1 V hV, ?_, fun g => ?_⟩
      · rw [matchedTensor_integral hE]
        exact (symTraceless s.n l).sub_mem
          ((Harmonics.isSymmetricTraceless_iff_mem _).mp (radialMean_mem hP hE m i k x V))
          ((symTraceless s.n l).smul_mem ρ
            ((Harmonics.isSymmetricTraceless_iff_mem _).mp (radialMean_mem hP hE 0 i k x V)))
      · rw [matchedTensor_integral hE, matchedTensor_integral hE,
          radialMean_rotation hr hE hsupp hP _ _ _ _ hV g,
          radialMean_rotation hr hE hsupp hP _ _ _ _ hV g]
        change _ = PointPositive.tensorRotCLM g (_ - ρ • _)
        rw [map_sub, map_smul]
        rfl
    · simp only [alongLine, ite_eq_right hy, norm_zero, hK.le, Submodule.zero_mem, true_and]
      intro g
      exact (map_zero (PointPositive.tensorRotCLM g)).symm
  · intro V V' hV hV' radius heq
    by_cases hy : y = Cal.ancestor s true i k x
    · subst y
      simp only [alongLine, ite_true, Function.comp_apply]
      refine (hag.2 V V' hV hV' radius heq).trans ?_
      obtain ⟨hb₀, hb⟩ := hscale k hik hkw
      calc
        _ ≤ K * (s.n : ℝ)^l * (C * (Q * D.b i.val)^A * 2^A * Real.exp (-c*radius)) :=
          by gcongr
        _ = _ := by rw [mul_pow]; ring
    · simp only [alongLine, ite_eq_right hy, sub_self, norm_zero]
      have hb := (hscale i le_rfl (hik.trans hkw)).1
      positivity

end
end SigmaModel.CalTrace

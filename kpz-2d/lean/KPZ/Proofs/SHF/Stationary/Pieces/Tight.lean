module

public import KPZ.Proofs.SHF.Stationary.Pieces.Setup
public import KPZ.Proofs.SHF.Stationary.Pieces.Mean
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import KPZ.Proofs.Common.GaussianKernels

/-!
# Lemma 4.5(i): uniform tightness of `Γ`

`paper-shf/sections/04-stationary.tex:121`. For `t_Γ ∈ [a, b]` and `g` supported in the ball of
radius `q`, `(p_{t_Γ} * g)(x) ≤ C p_{2b}(x) ‖g‖_1` (`kernel_le_far`), so the mean of `Γ_k` given
`𝓗_{s₀}` is at most `C ‖g‖_1 F_{2b}(ν^{(k)}_{s₀}, 0)` (`mean_S`). On the event
`{F_{2b}(ν^{(k)}_{s₀}, 0) ≤ M}` of `𝓗_{s₀}` the Markov inequality bounds `P[Γ_k > n']` by
`C ‖g‖_1 M / n'`, and the event has probability close to one uniformly in `k`
(`heatMass_upper`, from Lemma 4.3).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.PiecesProof

open Foundations

/-! ### Deterministic bounds -/

/-- For `a ≤ T ≤ b` and `‖y‖ ≤ q`: `p_T(y - x) ≤ (2b/a) e^{q²/(2a)} p_{2b}(0 - x)`. -/
theorem kernel_le_far {a b T q : ℝ} (ha : 0 < a) (haT : a ≤ T) (hTb : T ≤ b) {x y : Plane}
    (hy : ‖y‖ ≤ q) :
    heatKernel T (y - x) ≤ 2 * b / a * Real.exp (q ^ 2 / (2 * a)) * heatKernel (2 * b) (0 - x) := by
  have hT : 0 < T := ha.trans_le haT
  have hb : 0 < b := hT.trans_le hTb
  have hq : 0 ≤ q := (norm_nonneg y).trans hy
  set r := ‖y - x‖
  set n := ‖x‖
  have hn : n ≤ r + q := by
    have h : x = y - (y - x) := by abel
    calc n = ‖y - (y - x)‖ := by rw [← h]
      _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
      _ ≤ r + q := by linarith
  have hn2 : n ^ 2 ≤ 2 * r ^ 2 + 2 * q ^ 2 := by
    have h1 : n ^ 2 ≤ (r + q) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hn 2
    have h2 : 0 ≤ (r - q) ^ 2 := sq_nonneg _
    linarith
  have hexp : -r ^ 2 / (2 * T) ≤ q ^ 2 / (2 * a) + -n ^ 2 / (2 * (2 * b)) := by
    have h1 : n ^ 2 / (4 * b) ≤ r ^ 2 / (2 * b) + q ^ 2 / (2 * b) := by
      have he : r ^ 2 / (2 * b) + q ^ 2 / (2 * b) = (2 * r ^ 2 + 2 * q ^ 2) / (4 * b) := by
        field_simp
        ring
      rw [he]
      exact div_le_div_of_nonneg_right hn2 (by positivity)
    have h2 : r ^ 2 / (2 * b) ≤ r ^ 2 / (2 * T) :=
      div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (by linarith)
    have h3 : q ^ 2 / (2 * b) ≤ q ^ 2 / (2 * a) :=
      div_le_div_of_nonneg_left (sq_nonneg q) (by positivity) (by linarith)
    have h4 : -n ^ 2 / (2 * (2 * b)) = -(n ^ 2 / (4 * b)) := by ring
    have h5 : -r ^ 2 / (2 * T) = -(r ^ 2 / (2 * T)) := by ring
    rw [h4, h5]
    linarith
  unfold heatKernel
  rw [zero_sub, norm_neg]
  have hc : 2 * b / a * Real.exp (q ^ 2 / (2 * a)) *
      ((2 * Real.pi * (2 * b))⁻¹ * Real.exp (-n ^ 2 / (2 * (2 * b)))) =
      (2 * Real.pi * a)⁻¹ * Real.exp (q ^ 2 / (2 * a) + -n ^ 2 / (2 * (2 * b))) := by
    rw [Real.exp_add]
    field_simp
  rw [hc]
  have hinv : (2 * Real.pi * T)⁻¹ ≤ (2 * Real.pi * a)⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
  exact mul_le_mul hinv (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le
    (inv_nonneg.2 (by positivity))

/-- `(p_T * g)(x) ≤ C p_{2b}(0 - x) ∫ g` for `T ∈ [a, b]` and `g` supported in the ball of
radius `q`. -/
theorem conv_le {a b T q : ℝ} (ha : 0 < a) (haT : a ≤ T) (hTb : T ≤ b) {g : Plane → ℝ}
    (hq : ∀ y, g y ≠ 0 → ‖y‖ ≤ q) (x : Plane) :
    ∫⁻ y, ENNReal.ofReal (heatKernel T (y - x)) * ENNReal.ofReal (g y) ≤
      ENNReal.ofReal (2 * b / a * Real.exp (q ^ 2 / (2 * a))) *
        ENNReal.ofReal (heatKernel (2 * b) (0 - x)) * ∫⁻ y, ENNReal.ofReal (g y) := by
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun y => ?_
  by_cases hy : g y = 0
  · simp [hy]
  · gcongr
    rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (by linarith) ha.le) (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (kernel_le_far ha haT hTb (hq y hy))

/-- `∫ (p_T * g) dν ≤ C F_{2b}(ν, 0) ∫ g`. -/
theorem lintegral_conv_le {a b T q : ℝ} (ha : 0 < a) (haT : a ≤ T) (hTb : T ≤ b)
    {g : Plane → ℝ} (hq : ∀ y, g y ≠ 0 → ‖y‖ ≤ q) (ν : Measure Plane) :
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal (heatKernel T (y - x)) * ENNReal.ofReal (g y)) ∂ν ≤
      ENNReal.ofReal (2 * b / a * Real.exp (q ^ 2 / (2 * a))) * (∫⁻ y, ENNReal.ofReal (g y)) *
        heatMass (2 * b) ν 0 := by
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (2 * b / a * Real.exp (q ^ 2 / (2 * a))) *
        (∫⁻ y, ENNReal.ofReal (g y)) * ENNReal.ofReal (heatKernel (2 * b) (0 - x)) ∂ν := by
        refine lintegral_mono fun x => (conv_le ha haT hTb hq x).trans_eq ?_
        ring
    _ = _ := by
        have hm : Measurable (fun x : Plane => ENNReal.ofReal (heatKernel (2 * b) (0 - x))) :=
          (measurable_ofReal_heatKernel _).comp (measurable_const.sub measurable_id)
        rw [lintegral_const_mul _ hm]
        rfl

/-! ### Measurability and events of the past -/

section Generic

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}

omit [MeasurableSpace Ω] in
theorem swap_fst_helper {X V Ω : Type*} [MeasurableSpace X] [MeasurableSpace V]
    [MeasurableSpace Ω] {f : X × Ω → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun q : Ω × (X × V) => f (q.2.1, q.1)) :=
  hf.comp (measurable_snd.fst.prodMk measurable_fst)

omit [MeasurableSpace Ω] in
theorem swap_snd_helper {X V Ω : Type*} [MeasurableSpace X] [MeasurableSpace V]
    [MeasurableSpace Ω] {f : V × Ω → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun q : Ω × (X × V) => f (q.2.2, q.1)) :=
  hf.comp (measurable_snd.snd.prodMk measurable_fst)

omit [IsProbabilityMeasure P] in
/-- An integral against a product of random measures with densities is measurable. -/
theorem measurable_rep {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] (μX : Measure X)
    (μV : Measure V) [SFinite μX] [SFinite μV] {ρ : X → Ω → ℝ≥0∞} {K : V → Ω → ℝ≥0∞}
    (hρ : Measurable fun p : X × Ω => ρ p.1 p.2) (hK : Measurable fun p : V × Ω => K p.1 p.2)
    {F : X × V → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun ω => ∫⁻ u, F u ∂((μX.withDensity fun x => ρ x ω).prod
      (μV.withDensity fun w => K w ω))) := by
  have h (ω : Ω) : ∫⁻ u, F u ∂((μX.withDensity fun x => ρ x ω).prod
      (μV.withDensity fun w => K w ω)) = ∫⁻ u, ρ u.1 ω * K u.2 ω * F u ∂(μX.prod μV) :=
    lintegral_prod_withDensity _ _ (section_helper hρ ω) (section_helper hK ω) hF
  simp_rw [h]
  have hj : Measurable (fun q : Ω × (X × V) => ρ q.2.1 q.1 * K q.2.2 q.1 * F q.2) :=
    ((swap_fst_helper hρ).mul (swap_snd_helper hK)).mul (hF.comp measurable_snd)
  exact hj.lintegral_prod_right'

theorem measurable_pairK (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {p q : ℝ × ℝ × ℝ} (hp : p.2.1 < p.2.2) (hq : q.2.1 < q.2.2) :
    Measurable (fun u : ((Plane × Plane) × (Plane × Plane)) × Ω => pairK η d v ξ p q u.1 u.2) := by
  have hK1 : Measurable (fun u : (Plane × Plane) × Ω => pieceK η d v ξ p.2.1 p.2.2 u.1 u.2) :=
    measurable_kernel η hξ hd hv hdl hp
  have hK2 : Measurable (fun u : (Plane × Plane) × Ω => pieceK η d v ξ q.2.1 q.2.2 u.1 u.2) :=
    measurable_kernel η hξ hd hv hdl hq
  have hK1' : Measurable (fun u : ((Plane × Plane) × (Plane × Plane)) × Ω =>
      pieceK η d v ξ p.2.1 p.2.2 u.1.1 u.2) := comp_fst_helper hK1
  have hK2' : Measurable (fun u : ((Plane × Plane) × (Plane × Plane)) × Ω =>
      pieceK η d v ξ q.2.1 q.2.2 u.1.2 u.2) := comp_snd_helper hK2
  exact hK1'.mul hK2'

/-- `Γ` is measurable. -/
theorem measurable_pieces (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hH : IsStationarySolution η d v ξ P H) {s₀ : ℝ≥0}
    {pcs : List (ℝ × ℝ × ℝ)} (hp : IsPieceList s₀ pcs) {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun ω => piecesIntegral (heightMeasure H 1 s₀ ω)
      (pcs.map fun p => (p.1, kernelFlow η d v ξ p.2.1 p.2.2 ω)) g) := by
  have hρ : Measurable (fun p : Plane × Ω => dens H s₀ p.1 p.2) := measurable_density η hH s₀
  obtain ⟨hlen, hpos, hpw⟩ := hp
  rcases hlen with h1 | h2
  · obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 h1
    obtain ⟨-, -, hst⟩ := hpos p (by simp)
    simp only [piecesIntegral, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    have hK : Measurable (fun u : (Plane × Plane) × Ω => pieceK η d v ξ p.2.1 p.2.2 u.1 u.2) :=
      measurable_kernel η hξ hd hv hdl hst
    have h (ω : Ω) : ∫⁻ y, g y ∂heatJoin (heightMeasure H 1 (↑s₀) ω) p.1
        (kernelFlow η d v ξ p.2.1 p.2.2 ω) = ∫⁻ u, F1 p.1 g u ∂((volume.withDensity
          fun x => dens H s₀ x ω).prod ((volume : Measure (Plane × Plane)).withDensity
            fun w => pieceK η d v ξ p.2.1 p.2.2 w ω)) :=
      lintegral_one _ _ _ hg
    simp_rw [h]
    exact measurable_rep _ _ hρ hK (measurable_F1 p.1 hg)
  · obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 h2
    obtain ⟨-, -, hst₁⟩ := hpos p (by simp)
    obtain ⟨-, -, hst₂⟩ := hpos q (by simp)
    simp only [piecesIntegral, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    have hK1 : Measurable (fun u : (Plane × Plane) × Ω => pieceK η d v ξ p.2.1 p.2.2 u.1 u.2) :=
      measurable_kernel η hξ hd hv hdl hst₁
    have hK2 : Measurable (fun u : (Plane × Plane) × Ω => pieceK η d v ξ q.2.1 q.2.2 u.1 u.2) :=
      measurable_kernel η hξ hd hv hdl hst₂
    have : SigmaFinite (volume : Measure (Plane × Plane)) := inferInstance
    have : SFinite ((volume : Measure (Plane × Plane)).prod (volume : Measure (Plane × Plane))) :=
      inferInstance
    have h (ω : Ω) : ∫⁻ y, g y ∂heatJoin (heatJoin (heightMeasure H 1 (↑s₀) ω) p.1
        (kernelFlow η d v ξ p.2.1 p.2.2 ω)) q.1 (kernelFlow η d v ξ q.2.1 q.2.2 ω) =
        ∫⁻ u, F2 p.1 q.1 g u ∂((volume.withDensity fun x => dens H s₀ x ω).prod
          (((volume : Measure (Plane × Plane)).prod volume).withDensity
            fun w => pairK η d v ξ p q w ω)) := by
      have hm1 : Measurable (fun z => pieceK η d v ξ p.2.1 p.2.2 z ω) := section_helper hK1 ω
      have hm2 : Measurable (fun z => pieceK η d v ξ q.2.1 q.2.2 z ω) := section_helper hK2 ω
      rw [lintegral_two _ _ _ _ _ hg, kernelFlow_eq, kernelFlow_eq, prod_withDensity hm1 hm2]
      rfl
    simp_rw [h]
    exact measurable_rep _ _ hρ (measurable_pairK η hξ hd hv hdl hst₁ hst₂)
      (measurable_F2 p.1 q.1 hg)

/-- `F_b(ν_s, y)` as a function of the heights `(H_s, H_0)`. -/
@[expose] def hmG (b : ℝ) (y : Plane) (h : Height × Height) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (h.1 x - smoothedHeight (1 ^ 2) h.2 0)) *
    ENNReal.ofReal (heatKernel b (y - x))

theorem measurable_hmG (b : ℝ) (y : Plane) : Measurable (hmG b y) := by
  have hev : Measurable (fun p : Height × Plane => p.1 p.2) := continuous_eval.measurable
  have hsm : Measurable fun g : Height => smoothedHeight (1 ^ 2) g 0 :=
    maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have h1 : Measurable (fun q : (Height × Height) × Plane => q.1.1 q.2) :=
    hev.comp (measurable_fst.fst.prodMk measurable_snd)
  have h2 : Measurable (fun q : (Height × Height) × Plane => smoothedHeight (1 ^ 2) q.1.2 0) :=
    hsm.comp measurable_fst.snd
  have h3 : Measurable (fun q : (Height × Height) × Plane =>
      ENNReal.ofReal (heatKernel b (y - q.2))) :=
    (measurable_ofReal_heatKernel b).comp (measurable_const.sub measurable_snd)
  exact ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (h1.sub h2))).mul
    h3).lintegral_prod_right'

omit [MeasurableSpace Ω] in
theorem heatMass_eq_hmG (b s : ℝ) (y : Plane) (ω : Ω) :
    heatMass b (heightMeasure H 1 s ω) y = hmG b y (H s ω, H 0 ω) := by
  have h1 : Measurable (fun x => dens H s x ω) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((H s ω).continuous.measurable.sub_const _))
  have h2 : Measurable (fun x : Plane => ENNReal.ofReal (heatKernel b (y - x))) :=
    (measurable_ofReal_heatKernel b).comp (measurable_const.sub measurable_id)
  rw [heatMass, heightMeasure_eq, lintegral_withDensity_eq_lintegral_mul _ h1 h2]
  rfl

/-- The event `{F_b(ν_s, y) ≤ M}` is measurable and agrees almost surely with an event of the
noise before `s`. -/
theorem event_past (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hl : 0 < l) (hlt : l < ⊤)
    (hH : IsStationarySolution η d v ξ P H) {s : ℝ} (hs : 0 ≤ s) (b : ℝ) (y : Plane)
    (M : ℝ≥0∞) :
    MeasurableSet {ω | heatMass b (heightMeasure H 1 s ω) y ≤ M} ∧
      ∃ A' : Set Ω, MeasurableSet[noiseSigma ξ (Iic s ×ˢ univ)] A' ∧
        {ω | heatMass b (heightMeasure H 1 s ω) y ≤ M} =ᵐ[P] A' := by
  simp_rw [heatMass_eq_hmG]
  have hm : Measurable (fun ω => hmG b y (H s ω, H 0 ω)) :=
    (measurable_hmG b y).comp ((hH.measurable s).prodMk (hH.measurable 0))
  refine ⟨measurableSet_le hm measurable_const, ?_⟩
  obtain ⟨Gm, hGm, he⟩ := heights_aemeas η hξ hd hv hdl hl hlt hH hs (measurable_hmG b y)
  refine ⟨{ω | Gm ω ≤ M}, measurableSet_le hGm measurable_const, ?_⟩
  filter_upwards [he] with ω hω
  rw [hω]

end Generic

/-! ### The stationary sequence -/

section Seq

variable {η : Mollifier} {S : StationarySequence η (unitLength η (thetaStar η))}

theorem eps_le_side (hS : IsSeq S) (k : ℕ) :
    ENNReal.ofReal (S.eps k) ≤ ENNReal.ofReal (S.side k) := by
  apply ENNReal.ofReal_le_ofReal
  rw [eps_eq, refCutoff]
  have h0 : 0 < 2 * Real.pi / S.v k := div_pos (by positivity) (S.v_pos k)
  have h1 : Real.exp (-(2 * Real.pi / S.v k)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith [hS.side_ge k]

/-- The mean identity at the `k`-th equation. -/
theorem mean_S (hS : IsSeq S) (k : ℕ) {s₀ : ℝ≥0} {A : Set (S.Ω k)} (hA : MeasurableSet A)
    (hA' : ∃ A' : Set (S.Ω k), MeasurableSet[noiseSigma (S.ξ k) (Iic (s₀ : ℝ) ×ˢ univ)] A' ∧
      A =ᵐ[S.P k] A')
    {pcs : List (ℝ × ℝ × ℝ)} (hp : IsPieceList s₀ pcs) (g : C_c(Plane, ℝ)) :
    ∫⁻ ω in A, piecesENN (fun t => S.measure k t) (S.kernels k) s₀ pcs g ω ∂S.P k =
      ∫⁻ ω in A, ∫⁻ x, (∫⁻ y, ENNReal.ofReal (heatKernel (piecesTime pcs) (y - x)) *
        ENNReal.ofReal (g y)) ∂(S.measure k s₀ ω) ∂S.P k := by
  simp only [piecesENN, measure_eq]
  exact mean_pieces η (S.white k) (S.eps_pos k) (S.v_pos k).le (eps_le_side hS k)
    (side_pos hS k).1 (side_pos hS k).2 (S.stationary k) hA hA' hp
    (ENNReal.measurable_ofReal.comp g.continuous.measurable)

/-- `Γ_k` is measurable. -/
theorem measurable_S (hS : IsSeq S) (k : ℕ) {s₀ : ℝ≥0} {pcs : List (ℝ × ℝ × ℝ)}
    (hp : IsPieceList s₀ pcs) (g : C_c(Plane, ℝ)) :
    Measurable (fun ω => piecesENN (fun t => S.measure k t) (S.kernels k) s₀ pcs g ω) := by
  simp only [piecesENN, measure_eq]
  exact measurable_pieces η (S.white k).toIsWhiteNoise (S.eps_pos k) (S.v_pos k).le
    (eps_le_side hS k) (S.stationary k) hp (ENNReal.measurable_ofReal.comp g.continuous.measurable)

/-- **Uniform tightness**, in quantified form. -/
theorem tight_S (hS : IsSeq S) (s₀ : ℝ≥0) (g : C_c(Plane, ℝ)) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n' : ℕ, N ≤ n' → ∀ k (pcs : List (ℝ × ℝ × ℝ)), IsPieceList s₀ pcs →
      piecesTime pcs ∈ Icc a b →
      S.P k {ω | (n' : ℝ≥0∞) < piecesENN (fun t => S.measure k t) (S.kernels k) s₀ pcs g ω} ≤
        ε := by
  by_cases hεtop : ε = ⊤
  · exact ⟨0, fun _ _ _ _ _ _ => hεtop ▸ le_top⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, ∀ y, g y ≠ 0 → ‖y‖ ≤ q := by
    obtain ⟨q, hq⟩ := g.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
    exact ⟨q, fun y hy => by simpa using hq (subset_tsupport _ hy)⟩
  have hb : 0 < b := ha.trans_le hab
  set C : ℝ≥0∞ := ENNReal.ofReal (2 * b / a * Real.exp (q ^ 2 / (2 * a))) *
    ∫⁻ y, ENNReal.ofReal (g y) with hCdef
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport).lintegral_lt_top.ne
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  have hε2t : ε / 2 ≠ ⊤ := ENNReal.div_ne_top hεtop two_ne_zero
  have he : 0 < (ε / 2).toReal := ENNReal.toReal_pos hε2 hε2t
  obtain ⟨M, -, hMk⟩ := heatMass_upper hS (by positivity : (0 : ℝ) < 2 * b) s₀.coe_nonneg 0 he
  rw [ENNReal.ofReal_toReal hε2t] at hMk
  have hB : C * ENNReal.ofReal M ≠ ⊤ := ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hB hε2)
  refine ⟨N + 1, fun n' hn' k pcs hp hT => ?_⟩
  have hn0 : (n' : ℝ≥0∞) ≠ 0 := by
    have : 0 < n' := by omega
    exact_mod_cast this.ne'
  have hNn : (N : ℝ≥0∞) ≤ n' := by exact_mod_cast (by omega : N ≤ n')
  obtain ⟨hAm, hA'⟩ := event_past (P := S.P k) η (S.white k) (S.eps_pos k) (S.v_pos k).le
    (eps_le_side hS k) (side_pos hS k).1 (side_pos hS k).2 (S.stationary k) s₀.coe_nonneg
    (2 * b) 0 (ENNReal.ofReal M)
  simp only [← measure_eq] at hAm hA'
  set A := {ω | heatMass (2 * b) (S.measure k s₀ ω) 0 ≤ ENNReal.ofReal M} with hAdef
  set Γ := fun ω => piecesENN (fun t => S.measure k t) (S.kernels k) s₀ pcs g ω with hΓ
  have hsub : {ω | (n' : ℝ≥0∞) < Γ ω} ⊆
      {ω | ENNReal.ofReal M < heatMass (2 * b) (S.measure k s₀ ω) 0} ∪
        ({ω | (n' : ℝ≥0∞) ≤ Γ ω} ∩ A) := by
    intro ω hω
    by_cases h : heatMass (2 * b) (S.measure k s₀ ω) 0 ≤ ENNReal.ofReal M
    · exact Or.inr ⟨show (n' : ℝ≥0∞) ≤ Γ ω from le_of_lt hω, h⟩
    · exact Or.inl (not_le.1 h)
  have hint : ∫⁻ ω in A, Γ ω ∂S.P k ≤ C * ENNReal.ofReal M := by
    rw [hΓ, mean_S hS k hAm hA' hp g]
    calc _ ≤ ∫⁻ ω in A, C * heatMass (2 * b) (S.measure k s₀ ω) 0 ∂S.P k :=
          lintegral_mono fun ω => lintegral_conv_le ha hT.1 hT.2 hq _
      _ ≤ ∫⁻ _ in A, C * ENNReal.ofReal M ∂S.P k :=
          setLIntegral_mono measurable_const fun ω hω => mul_le_mul_right hω C
      _ = C * ENNReal.ofReal M * S.P k A := setLIntegral_const _ _
      _ ≤ C * ENNReal.ofReal M := mul_le_of_le_one_right' prob_le_one
  have hmark : S.P k ({ω | (n' : ℝ≥0∞) ≤ Γ ω} ∩ A) ≤ ε / 2 := by
    rw [← Measure.restrict_apply' hAm]
    refine (meas_ge_le_lintegral_div (measurable_S hS k hp g).aemeasurable hn0
      (ENNReal.natCast_ne_top n')).trans ?_
    refine ENNReal.div_le_of_le_mul ?_
    calc _ ≤ C * ENNReal.ofReal M := hint
      _ = C * ENNReal.ofReal M / (ε / 2) * (ε / 2) := (ENNReal.div_mul_cancel hε2 hε2t).symm
      _ ≤ (N : ℝ≥0∞) * (ε / 2) := mul_le_mul_left hN.le _
      _ ≤ ε / 2 * n' := by rw [mul_comm]; exact mul_le_mul_right hNn _
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hMk k) hmark
    _ = ε := ENNReal.add_halves ε

/-- **Lemma 4.5(i), uniform tightness.** -/
theorem tightness (hS : IsSeq S) (φ : ℕ → ℕ) (s₀ : ℝ≥0) (g : C_c(Plane, ℝ)) :
    ∀ a b : ℝ, 0 < a → a ≤ b →
      Tendsto (fun n' : ℕ => ⨆ k, ⨆ (pcs : List (ℝ × ℝ × ℝ))
          (_ : IsPieceList s₀ pcs ∧ piecesTime pcs ∈ Set.Icc a b),
          S.P (φ k) {ω | (n' : ℝ≥0∞) <
            piecesENN (fun t => S.measure (φ k) t) (S.kernels (φ k)) s₀ pcs g ω})
        atTop (𝓝 0) := by
  intro a b ha hab
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨N, hN⟩ := tight_S hS s₀ g ha hab hε
  exact ⟨N, fun n' hn' => iSup_le fun k => iSup₂_le fun pcs hp =>
    hN n' hn' (φ k) pcs hp.1 hp.2⟩

end Seq

end KPZ.SHF.PiecesProof

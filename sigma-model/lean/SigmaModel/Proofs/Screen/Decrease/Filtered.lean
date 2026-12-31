module
public import SigmaModel.Proofs.Screen.Decrease.Spectral
public import SigmaModel.Proofs.Screen.Decrease.GraphScale
public import SigmaModel.Proofs.Screen.Decrease.FilterTail
public import SigmaModel.Proofs.Bg.Oper.Spectrum.Calculus
public import SigmaModel.Proofs.Bg.Forms.HilbertMiddle.Middle
public import SigmaModel.Proofs.Cluster.Profile.WaveFilter

/-! Filtered adjunction of the commutator and the three inverse-norm pairings, L6055–L6072. -/

public section
open MeasureTheory
open scoped NNReal ENat InnerProductSpace
namespace SigmaModel.ScreenDecrease
open Bg FormCalc Spectrum HeatCalculus ScreenWaveProof

/-- The real filter at unit time in the scaled graph is a bounded symbol. -/
theorem filter_isSymbol {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (P : (ℝ≥0 → ℂ) → E →L[ℂ] E) (hP : IsCalculus P) :
    IsSymbol (fun z => (filterSymbol z : ℂ)) := by
  let m (t : ℝ) (z : ℝ≥0) : ℂ := (Real.cos (t * Real.sqrt z) : ℂ)
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hm : Measurable (Function.uncurry m) := by unfold m Function.uncurry; fun_prop
  have hb (t : ℝ) (z : ℝ≥0) : ‖m t z‖ ≤ (1 : ℝ) := by
    rw [show m t z = (Real.cos (t * Real.sqrt z) : ℂ) from rfl,
      Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have h := (SpectrumAverage.proof E P hP ℝ μ m (fun _ => 1)
    hm (integrable_const 1) hb).1
  convert h using 1
  funext z
  rw [filter_eq, intervalIntegral.integral_of_le zero_le_one, ← integral_complex_ofReal]

/-- L6053, in the spectral variable of the graph at the entry speed. -/
theorem filter_scalar : ∃ C : ℝ, 0 < C ∧
    ∀ z : ℝ≥0, filterSymbol z ^ 2 ≤ C * (1+(z : ℝ))⁻¹ ∧
      (1-filterSymbol z)^2*(1+(z : ℝ)) ≤ C*(z : ℝ) := by
  obtain ⟨C,hC,h⟩ := ScreenWaveFilter.proof
  refine ⟨C,hC,fun z => ?_⟩
  have he := h 1 1 z zero_lt_one zero_le_one z.2
  obtain ⟨_,h₁,h₂⟩ := he
  simpa [filterSymbol, screenResolvent, div_inv_eq_mul] using And.intro h₁ h₂

/-- The norm estimate for the filter, with the unfiltered inverse norm. -/
theorem filter_norm_le {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G : Submodule ℂ (WithLp 2 (E × F))} [G.HasOrthogonalProjection]
    {P : (ℝ≥0 → ℂ) → E →L[ℂ] E} (hP : IsFormCalculus G P)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ z : ℝ≥0, filterSymbol z ^ 2 ≤ C*(1+(z : ℝ))⁻¹)
    (U : E) :
    ‖P (fun z => (filterSymbol z : ℂ)) U‖ ≤ √C * ‖minPair G U‖ := by
  have h := multiplier_le hP (filter_isSymbol P hP.calculus) hc U
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hC]
  exact h

/-- The error in replacing a pairing by the filtered pairing. -/
theorem filter_error_le {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G : Submodule ℂ (WithLp 2 (E × F))} [G.HasOrthogonalProjection]
    {P : (ℝ≥0 → ℂ) → E →L[ℂ] E} (hP : IsFormCalculus G P)
    {C : ℝ} (hC : 0 < C) (hc : ∀ z : ℝ≥0, (1-filterSymbol z)^2*(1+(z : ℝ)) ≤ C*z)
    (U V : E) (D : F) (hD : WithLp.toLp 2 (V,D) ∈ G) :
    ‖⟪U-P (fun z => (filterSymbol z : ℂ)) U,V⟫_ℂ‖ ≤ √C * ‖minPair G U‖ * ‖D‖ := by
  have hq := symbolSub (symbolConst 1) (filter_isSymbol P hP.calculus)
  have he : (fun z : ℝ≥0 => ((1-filterSymbol z : ℝ) : ℂ)) =
      fun z => 1-(filterSymbol z : ℂ) := by funext z; push_cast; rfl
  have hs : IsSymbol (fun z : ℝ≥0 => ((1-filterSymbol z : ℝ) : ℂ)) := he ▸ hq
  have h := multiplier_pair_le hP hs hC hc U V D hD
  rw [he, calculusSub hP.calculus (symbolConst 1) (filter_isSymbol P hP.calculus),
    hP.calculus.one, sub_apply, one_apply_eq_self] at h
  exact h

private theorem bracket_scalar {a d : ℝ} (ha : 1 ≤ a) (hd : 0 < d)
    (z x y t : ℂ) (h : (d : ℂ) * ((a : ℂ)*z+x+y) = t) :
    ‖z‖ ≤ ‖t‖/d + ‖x‖ + ‖y‖ := by
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have he : (a : ℂ)*z = t/(d : ℂ)-x-y := by
    apply (mul_left_cancel₀ hd')
    calc
      _ = t - (d : ℂ)*x - (d : ℂ)*y := by linear_combination h
      _ = _ := by field_simp [hd']
  have h₁ : ‖(a : ℂ)*z‖ = a*‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h₂ : ‖t/(d : ℂ)‖ = ‖t‖/d := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  calc
    _ ≤ a*‖z‖ := by nlinarith [norm_nonneg z]
    _ = ‖(a : ℂ)*z‖ := h₁.symm
    _ ≤ _ := by
      rw [he]
      exact (norm_sub_le _ _).trans (by rw [← h₂]; linarith [norm_sub_le (t/(d : ℂ)) x])

/-- The bounded filter intertwines the two consecutive Hodge graphs. -/
theorem filter_adj_commute {ι : Type} [Fintype ι] {n : ℕ}
    {F : (ι → Amb n) → ℝ} (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) (R : ι → ℝ) :
    let ν := expLaw F
    ∀ P₁ P₂,
      IsFormCalculus (hodgeGraph ℂ ν R 0) P₁ →
      IsFormCalculus (hodgeGraph ℂ ν R 1) P₂ →
      ∀ (T : FormSp ℂ ν 2) (Z : FormSp ℂ ν 1),
        GraphAdjoint (extGraph ℂ ν R 1) T Z →
        GraphAdjoint (extGraph ℂ ν R 1)
          (P₂ (fun z => (filterSymbol z : ℂ)) T) (P₁ (fun z => (filterSymbol z : ℂ)) Z) := by
  intro ν P₁ P₂ h₁ h₂ T Z hT
  let := Codifferential.finite_expLaw hF.continuous
  let G₀ := extGraph ℂ ν R 0
  let G₁ := extGraph ℂ ν R 1
  let G₂ := extGraph ℂ ν R 2
  exact (HilbertComplexMiddle.proof (FormSp ℂ ν 0) (FormSp ℂ ν 1) (FormSp ℂ ν 2)
    (FormSp ℂ ν 3) G₀ G₁ G₂ (closed_ext hF R 1)
    (ExtGraphComplex.proof ℂ ι n 0 ν R).1 (ExtGraphComplex.proof ℂ ι n 1 ν R).1
    P₁ P₂ h₁ h₂ _ (filter_isSymbol P₁ h₁.calculus)).2 T Z hT

/-- The pairing bound after the adjunction, retaining the two dual form norms. -/
theorem filter_pairing_bound {E F E' F' : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    {G₁ : Submodule ℂ (WithLp 2 (E × F))} [G₁.HasOrthogonalProjection]
    {G₂ : Submodule ℂ (WithLp 2 (E' × F'))} [G₂.HasOrthogonalProjection]
    {P₁ : (ℝ≥0 → ℂ) → E →L[ℂ] E} {P₂ : (ℝ≥0 → ℂ) → E' →L[ℂ] E'}
    (h₁ : IsFormCalculus G₁ P₁) (h₂ : IsFormCalculus G₂ P₂)
    (C : ℝ) (hC : 0 < C)
    (hfilter : ∀ z : ℝ≥0, filterSymbol z^2 ≤ C*(1+(z : ℝ))⁻¹ ∧
      (1-filterSymbol z)^2*(1+(z : ℝ)) ≤ C*z)
    (U W O V : E) (T d : E') (D : F)
    (hD : WithLp.toLp 2 (V,D) ∈ G₁)
    (a s tail : ℝ) (ha : 1 ≤ a) (hs : 0 < s) :
    let Q₁ := P₁ (fun z => (filterSymbol z : ℂ))
    let Q₂ := P₂ (fun z => (filterSymbol z : ℂ))
    (s : ℂ)*((a : ℂ)*⟪Q₁ U,V⟫_ℂ+⟪Q₁ W,V⟫_ℂ+⟪Q₁ O,V⟫_ℂ) = ⟪Q₂ T,d⟫_ℂ →
    ‖⟪Q₁ O,V⟫_ℂ‖ ≤ tail →
    ‖⟪U,V⟫_ℂ‖ ≤ √C * ‖minPair G₁ U‖ * ‖D‖ +
      √C * ‖minPair G₂ T‖ * ‖d‖/s + √C * ‖minPair G₁ W‖ * ‖V‖ + tail := by
  intro Q₁ Q₂ heq htail
  have hbr := bracket_scalar ha hs _ _ _ _ heq
  have he := filter_error_le h₁ hC (fun z => (hfilter z).2) U V D hD
  have hT := filter_norm_le h₂ hC.le (fun z => (hfilter z).1) T
  have hW := filter_norm_le h₁ hC.le (fun z => (hfilter z).1) W
  have ht' : ‖⟪Q₂ T,d⟫_ℂ‖/s ≤ √C * ‖minPair G₂ T‖ * ‖d‖/s :=
    div_le_div_of_nonneg_right ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) hs.le
  have hw' : ‖⟪Q₁ W,V⟫_ℂ‖ ≤ √C * ‖minPair G₁ W‖ * ‖V‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  have hsplit : ⟪U,V⟫_ℂ = ⟪U-Q₁ U,V⟫_ℂ + ⟪Q₁ U,V⟫_ℂ := by
    rw [← inner_add_left, sub_add_cancel]
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith [he, hbr, ht', hw', htail])

/-- Existence of the spectral calculus on the smooth finite-volume Hodge graph. -/
theorem hodge_calculus_exists {ι : Type} [Fintype ι] {n : ℕ}
    {F : (ι → Amb n) → ℝ} (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) (w : ι → ℝ) (p : ℕ) :
    ∃ P, IsFormCalculus (hodgeGraph ℂ (expLaw F) w p) P :=
  SpectrumCalculus.proof (FormSp ℂ (expLaw F) (p+1)) (PairSp ℂ (expLaw F) p)
    (hodgeGraph ℂ (expLaw F) w p) (closed_hodge hF w p)

private theorem inner_linear_four {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q : E →L[ℂ] E) (s a : ℝ) (U W O V : E) :
    ⟪Q ((s : ℂ) • ((a : ℂ) • U + W + O)),V⟫_ℂ =
      (s : ℂ)*((a : ℂ)*⟪Q U,V⟫_ℂ+⟪Q W,V⟫_ℂ+⟪Q O,V⟫_ℂ) := by
  simp only [map_add, map_smul, inner_smul_left, inner_add_left, Complex.conj_ofReal]

private theorem filter_hodge_pairing {ι : Type} [Fintype ι] {n : ℕ}
    {ν : Measure (Config ι n)} (R : ι → ℝ)
    (P₁ : (ℝ≥0 → ℂ) → FormSp ℂ ν 1 →L[ℂ] FormSp ℂ ν 1)
    (P₂ : (ℝ≥0 → ℂ) → FormSp ℂ ν 2 →L[ℂ] FormSp ℂ ν 2)
    (h₁ : IsFormCalculus (hodgeGraph ℂ ν R 0) P₁)
    (h₂ : IsFormCalculus (hodgeGraph ℂ ν R 1) P₂)
    (C : ℝ) (hC : 0 < C)
    (hfilter : ∀ z : ℝ≥0, filterSymbol z^2 ≤ C*(1+(z : ℝ))⁻¹ ∧
      (1-filterSymbol z)^2*(1+(z : ℝ)) ≤ C*z)
    (U W O V : FormSp ℂ ν 1) (T : FormSp ℂ ν 2) (D : PairSp ℂ ν 0)
    (hD : WithLp.toLp 2 (V,D) ∈ hodgeGraph ℂ ν R 0)
    (a s tail : ℝ) (ha : 1 ≤ a) (hs : 0 < s) :
    let Q₁ := P₁ (fun z => (filterSymbol z : ℂ))
    let Q₂ := P₂ (fun z => (filterSymbol z : ℂ))
    (s : ℂ)*((a : ℂ)*⟪Q₁ U,V⟫_ℂ+⟪Q₁ W,V⟫_ℂ+⟪Q₁ O,V⟫_ℂ) = ⟪Q₂ T,D.snd⟫_ℂ →
    ‖⟪Q₁ O,V⟫_ℂ‖ ≤ tail →
    ‖⟪U,V⟫_ℂ‖ ≤ √C * ‖minPair (hodgeGraph ℂ ν R 0) U‖ * ‖D‖ +
      √C * ‖minPair (hodgeGraph ℂ ν R 1) T‖ * ‖D.snd‖/s +
      √C * ‖minPair (hodgeGraph ℂ ν R 0) W‖ * ‖V‖ + tail :=
  filter_pairing_bound (E := FormSp ℂ ν 1) (F := PairSp ℂ ν 0)
    (E' := FormSp ℂ ν 2) (F' := PairSp ℂ ν 1)
    h₁ h₂ C hC hfilter U W O V T D.snd D hD a s tail ha hs

/-- The cutoff pairing apart from the discarded-score estimate. -/
theorem filter_form_pair_bound {ι : Type} [Fintype ι] {n : ℕ}
    {F : (ι → Amb n) → ℝ} (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) (s : ℝ) (hs : 0 < s)
    (C : ℝ) (hC : 0 < C)
    (hfilter : ∀ z : ℝ≥0, filterSymbol z^2 ≤ C*(1+(z : ℝ))⁻¹ ∧
      (1-filterSymbol z)^2*(1+(z : ℝ)) ≤ C*z) :
    let ν := expLaw F
    let R := fun _ : ι => s
    ∀ P₁ P₂,
      IsFormCalculus (hodgeGraph ℂ ν R 0) P₁ →
      IsFormCalculus (hodgeGraph ℂ ν R 1) P₂ →
      ∀ (U W O V : FormSp ℂ ν 1) (T : FormSp ℂ ν 2) (D : PairSp ℂ ν 0)
        (a tail : ℝ), 1 ≤ a →
        GraphAdjoint (extGraph ℂ ν R 1) T ((s : ℂ) • ((a : ℂ) • U+W+O)) →
        WithLp.toLp 2 (V,D) ∈ hodgeGraph ℂ ν R 0 →
        ‖⟪P₁ (fun z => (filterSymbol z : ℂ)) O,V⟫_ℂ‖ ≤ tail →
        ‖⟪U,V⟫_ℂ‖ ≤ √C * ‖minPair (hodgeGraph ℂ ν R 0) U‖ * ‖D‖ +
          √C * ‖minPair (hodgeGraph ℂ ν R 1) T‖ * ‖D.snd‖ / s +
          √C * ‖minPair (hodgeGraph ℂ ν R 0) W‖ * ‖V‖ + tail := by
  intro ν R P₁ P₂ h₁ h₂ U W O V T D a tail ha hAdj hD htail
  let G₁ := hodgeGraph ℂ ν R 0
  let G₂ := hodgeGraph ℂ ν R 1
  let m := fun z : ℝ≥0 => (filterSymbol z : ℂ)
  let Q₁ := P₁ m
  let Q₂ := P₂ m
  have hAdj' := filter_adj_commute hF R P₁ P₂ h₁ h₂ T _ hAdj
  have hpair := hAdj' (WithLp.toLp 2 (V,D.snd)) hD.2
  have heq : (s : ℂ)*((a : ℂ)*⟪Q₁ U,V⟫_ℂ+⟪Q₁ W,V⟫_ℂ+⟪Q₁ O,V⟫_ℂ) =
      ⟪Q₂ T,D.snd⟫_ℂ := (inner_linear_four Q₁ s a U W O V).symm.trans hpair
  exact filter_hodge_pairing R P₁ P₂ h₁ h₂ C hC hfilter U W O V T D hD
    a s tail ha hs heq htail


/-- The graph-level estimate for a cutoff test. The last score uses the wave tail. -/
theorem filtered_bracket_bound {ι : Type} [Fintype ι] {n : ℕ}
    (β r k : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hn : 3 ≤ n) (hβ : 0 < β) (hr : 1 ≤ r)
    (hc : ∀ x y, c x y = c y x ∧ 0 ≤ c x y) (hd : ∀ x, ∑ y, c x y ≤ 4)
    (ρ : ι → ℕ∞) (hρ : ∀ x y, c x y ≠ 0 → ρ x ≤ ρ y + 1)
    (C : ℝ) (hC : 0 < C)
    (hfilter : ∀ z : ℝ≥0, filterSymbol z^2 ≤ C*(1+(z : ℝ))⁻¹ ∧
      (1-filterSymbol z)^2*(1+(z : ℝ)) ≤ C*z) :
    let ν := expLaw (fun u => pairPotential β c g u + k)
    let s := r / √β
    let R := fun _ : ι => s
    ∀ (U W O V : FormSp ℂ ν 1) (T : FormSp ℂ ν 2) (D : PairSp ℂ ν 0)
      (a : ℝ), 1 ≤ a → ∀ j : ℕ,
      GraphAdjoint (extGraph ℂ ν R 1) T
        ((s : ℂ) • ((a : ℂ) • U + W + O)) →
      WithLp.toLp 2 (V,D) ∈ hodgeGraph ℂ ν R 0 →
      IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) O O →
      IsLabelMul (fun l => if (j : ℕ∞) ≤ ρ (l 0) then 1 else 0) V V →
      ‖⟪U,V⟫_ℂ‖ ≤
        √C * ‖minPair (hodgeGraph ℂ ν R 0) U‖ * ‖D‖ +
        √C * ‖minPair (hodgeGraph ℂ ν R 1) T‖ * ‖D.snd‖ / s +
        √C * ‖minPair (hodgeGraph ℂ ν R 0) W‖ * ‖V‖ +
        (4*r^2)^j / (Nat.factorial (2*j) : ℝ) * (‖O‖*‖V‖) := by
  intro ν s R U W O V T D a ha j hAdj hD hO hV
  have hpot : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => pairPotential β c g u + k) :=
    (pair_smooth β c g).add contDiff_const
  have hs : 0 < s := div_pos (by linarith) (Real.sqrt_pos.2 hβ)
  obtain ⟨P₁,h₁⟩ := hodge_calculus_exists hpot R 0
  obtain ⟨P₂,h₂⟩ := hodge_calculus_exists hpot R 1
  have htail : ‖⟪P₁ (fun z => (filterSymbol z : ℂ)) O,V⟫_ℂ‖ ≤
      (4*r^2)^j / (Nat.factorial (2*j) : ℝ) * (‖O‖*‖V‖) :=
    filter_tail β r k c g hn hβ hr hc hd ρ hρ P₁ h₁ O V j hO hV
  exact filter_form_pair_bound hpot s hs C hC hfilter P₁ P₂ h₁ h₂ U W O V T D a _
    ha hAdj hD htail

end SigmaModel.ScreenDecrease

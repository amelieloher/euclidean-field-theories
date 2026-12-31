module
public import SigmaModel.Proofs.Screen.Decrease.Filtered
public import SigmaModel.Proofs.Screen.Decrease.BoxComplex

/-! Conditional version of the pairing estimate L6055–L6072. -/

public section
open MeasureTheory
open scoped ENat NNReal InnerProductSpace
namespace SigmaModel.ScreenDecrease
open FormCalc Bg ScreenInterior ScreenWaveProof

private theorem filter_on_law {ι : Type} [Fintype ι] {n : ℕ}
    (β r k : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (hn : 3 ≤ n) (hβ : 0 < β) (hr : 1 ≤ r)
    (hc : ∀ x y, c x y = c y x ∧ 0 ≤ c x y) (hd : ∀ x, ∑ y, c x y ≤ 4)
    (ρ : ι → ℕ∞) (hρ : ∀ x y, c x y ≠ 0 → ρ x ≤ ρ y + 1)
    (C : ℝ) (hC : 0 < C) (hfilter : ∀ z : ℝ≥0, filterSymbol z^2 ≤ C*(1+(z : ℝ))⁻¹ ∧
      (1-filterSymbol z)^2*(1+(z : ℝ)) ≤ C*z)
    (ν : Measure (Config ι n)) (hν : ν = expLaw (fun u => pairPotential β c g u + k)) :
    let s := r / √β
    let R := fun _ : ι => s
    ∀ (U W O V : FormSp ℂ ν 1) (T : FormSp ℂ ν 2) (D : PairSp ℂ ν 0)
      (a : ℝ), 1 ≤ a → ∀ j : ℕ,
      GraphAdjoint (extGraph ℂ ν R 1) T ((s : ℂ) • ((a : ℂ) • U+W+O)) →
      WithLp.toLp 2 (V,D) ∈ hodgeGraph ℂ ν R 0 →
      IsLabelMul (fun l => if ρ (l 0) = 0 then 1 else 0) O O →
      IsLabelMul (fun l => if (j : ℕ∞) ≤ ρ (l 0) then 1 else 0) V V →
      ‖⟪U,V⟫_ℂ‖ ≤
        √C * ‖minPair (hodgeGraph ℂ ν R 0) U‖ * ‖D‖ +
        √C * ‖minPair (hodgeGraph ℂ ν R 1) T‖ * ‖D.snd‖ / s +
        √C * ‖minPair (hodgeGraph ℂ ν R 0) W‖ * ‖V‖ +
        (4*r^2)^j / (Nat.factorial (2*j) : ℝ) * (‖O‖*‖V‖) := by
  subst ν
  exact filtered_bracket_bound β r k c g hn hβ hr hc hd ρ hρ C hC hfilter

/-- A rescaled complex cutoff pair in the graph of the filter. -/
theorem scaled_cutoff_pair {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}
    (c : ComplexForms ν) {β h r : ℝ} (hβ : 0 < β) (hh : 0 < h) (hr : 0 < r)
    (Y : FormSp ℝ ν 1) (D : PairSp ℝ ν 0)
    (hD : WithLp.toLp 2 (Y,D) ∈ hodgeGraph ℝ ν (fun _ => h / √β) 0) :
    let V := c.real 1 Y
    let E := ((r/h : ℝ) : ℂ) • WithLp.toLp 2 (c.real 0 D.fst,c.real 2 D.snd)
    WithLp.toLp 2 (V,E) ∈ hodgeGraph ℂ ν (fun _ => r / √β) 0 ∧
      ‖E‖ = r/h*‖D‖ ∧ ‖E.snd‖ ≤ r/h*‖D‖ := by
  intro V E
  have hgraph := hodge_scale (r/h) (h/√β) (div_pos hr hh).ne' V _
    (c.real_hodge 0 (fun _ => h/√β) Y D hD)
  have hw : (fun _ : ι => r/h*(h/√β)) = (fun _ : ι => r/√β) := by
    funext x
    field_simp [hh.ne']
  rw [hw] at hgraph
  have hnorm : ‖WithLp.toLp 2 (c.real 0 D.fst,c.real 2 D.snd)‖ = ‖D‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 D]
    change ‖c.real 0 D.fst‖^2+‖c.real 2 D.snd‖^2 = _
    rw [c.real_norm, c.real_norm]
  have he : ‖E‖ = r/h*‖D‖ := by
    dsimp [E]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr hh), hnorm]
  refine ⟨hgraph,he,?_⟩
  rw [← he]
  exact WithLp.norm_snd_le _ E

private theorem rescale_pair_bound {C β r h u u' t w v v' d e e' tail o b : ℝ}
    (_hβ : 0 < β) (hr : 0 < r) (hh : 0 < h)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hw : 0 ≤ w) (ho : 0 ≤ o) (htail : 0 ≤ tail)
    (hu : u ≤ u') (hv : v ≤ v') (he : e = r/h*d) (he' : e' ≤ r/h*d)
    (hb : b ≤ √C*u*e + √C*t*e'/(r/√β) + √C*w*v + tail*(o*v)) :
    b ≤ √C*(r/h)*u'*d + √C*(√β/h)*t*d + √C*w*v' + tail*(o*v') := by
  have hD : 0 ≤ r/h*d := mul_nonneg (div_nonneg hr.le hh.le) hd
  have hs : 0 ≤ r/√β := div_nonneg hr.le (Real.sqrt_nonneg _)
  rw [he] at hb
  refine hb.trans ?_
  calc
    _ ≤ √C*u'*(r/h*d) + √C*t*(r/h*d)/(r/√β) + √C*w*v' + tail*(o*v') :=
      add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)) hD)
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left he' (mul_nonneg (Real.sqrt_nonneg _) ht)) hs))
        (mul_le_mul_of_nonneg_left hv (mul_nonneg (Real.sqrt_nonneg _) hw)))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv ho) htail)
    _ = _ := by
      field_simp [hr.ne', hh.ne', (Real.sqrt_pos.2 _hβ).ne']

/-- The fibre estimate in terms of the original (real) pair and the continuous sources. -/
theorem fibre_pair_bound {n t w : ℕ} (hn : 3 ≤ n)
    (β r h : ℝ) (hβ : 0 < β) (hr : 1 ≤ r) (hh : 0 < h)
    (X : Finset (Site t w)) (hX : ∃ x, x ∉ X)
    (f : Site t w → Site t w → ℝ) (A : Fin n × Fin n)
    (hA : A ∈ planes n) (hdiag : ∀ x, f x x = 1) (hsymm : ∀ x y, f x y = f y x)
    (P : Set (Site t w)) (hP : ∀ x : X, x.val ∉ P → boundaryLayer X h x = 0)
    (C : ℝ) (hC : 0 < C) (hfilter : ∀ z : ℝ≥0, filterSymbol z^2 ≤ C*(1+(z : ℝ))⁻¹ ∧
      (1-filterSymbol z)^2*(1+(z : ℝ)) ≤ C*z)
    (η : Config (Site t w) n) (c : ComplexForms (condLaw β X η)) :
    let ν := condLaw β X η
    let U := rotArr (𝕜 := ℝ) (fun _ : Site t w => 1) (fun _ => planeGen A.1 A.2)
    let Y := (boxPair β h X U η).fst
    let W := fun q I => (commOneSource β X f A P q I : ℂ)
    let O := fun q I => (commOneSource β X f A Pᶜ q I : ℂ)
    ∀ (V : FormSp ℝ ν 1) (D : PairSp ℝ ν 0),
      IsLabelMul (fun l : Fin 1 → X => screenInteriorCutoff X h (l 0)) Y V →
      WithLp.toLp 2 (V,D) ∈ hodgeGraph ℝ ν (fun _ => h/√β) 0 →
      ‖V‖ ≤ ‖Y‖ →
      |⟪boxCls β X U η,V⟫_ℝ| ≤
        √C*(r/h)*‖boxPair β r X U η‖*‖D‖ +
        √C*(√β/h)*√(screenBoxInverse β r X (commTwoSource X f A) η)*‖D‖ +
        √C*√(screenBoxInverse β r X W η)*‖boxPair β h X U η‖ +
        (4*r^2)^⌊h⌋₊/(Nat.factorial (2*⌊h⌋₊) : ℝ) *
          (‖boxCls β X O η‖*‖boxPair β h X U η‖) := by
  intro ν U Y W O V D hV hD hnorm
  let Uc := c.real 1 (boxCls β X U η)
  let Vc := c.real 1 V
  let T := boxCls β X (commTwoSource X f A) η
  let Wc := boxCls β X W η
  let Oc := boxCls β X O η
  let s := r / √β
  let E := ((r/h : ℝ) : ℂ) • WithLp.toLp 2 (c.real 0 D.fst,c.real 2 D.snd)
  obtain ⟨hE,hEn,hEs⟩ := scaled_cutoff_pair c hβ hh (by linarith : 0 < r) V D hD
  have hAdj := complex_box_bracket hn β hβ X f A hA hdiag hsymm P η c
  have hAdj' := adjoint_scale s 1 (div_pos (by linarith) (Real.sqrt_pos.2 hβ)).ne' _ _ hAdj
  rw [mul_one] at hAdj'
  obtain ⟨k,hk⟩ := box_law (by omega : 0 < n) β X η
  have hOL := discarded_label_layer (by omega : 0 < n) β h X f A P η hP
  have hVL := cutoff_label_layer X hh (c.real 1 Y) Vc (c.real_label 1 _ Y V hV)
  have hp := filter_on_law β r k (bondCount Subtype.val) (exteriorField X η) hn hβ hr
    (fun x y => ⟨boxBond_symm x y,boxBond_nonneg x y⟩) boxBond_row
    (boundaryLayer X h) (boundaryLayer_step hX h) C hC hfilter ν hk
    Uc Wc Oc Vc T E ((n : ℝ)-2) (by
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith) ⌊h⌋₊ hAdj' hE hOL hVL
  have hU₀ : ‖minPair (extGraph ℂ ν (fun _ => s) 1) Uc‖ = ‖boxPair β r X U η‖ :=
    c.real_minPair_norm 1 _ (boxCls β X U η)
  have hU : ‖minPair (hodgeGraph ℂ ν (fun _ => s) 0) Uc‖ ≤ ‖boxPair β r X U η‖ :=
    (hodge_minPair_le (fun _ => s) Uc).trans_eq hU₀
  have hVn : ‖Vc‖ ≤ ‖boxPair β h X U η‖ :=
    (c.real_norm 1 V).le.trans (hnorm.trans (WithLp.norm_fst_le _ _))
  have hT : ‖minPair (hodgeGraph ℂ ν (fun _ => s) 1) T‖ =
      √(screenBoxInverse β r X (commTwoSource X f A) η) :=
    (Real.sqrt_sq (norm_nonneg _)).symm
  have hW : ‖minPair (hodgeGraph ℂ ν (fun _ => s) 0) Wc‖ =
      √(screenBoxInverse β r X W η) := (Real.sqrt_sq (norm_nonneg _)).symm
  have hreal : ‖⟪Uc,Vc⟫_ℂ‖ = |⟪boxCls β X U η,V⟫_ℝ| := by
    rw [show ⟪Uc,Vc⟫_ℂ = (⟪boxCls β X U η,V⟫_ℝ : ℂ) from c.real_inner 1 _ _,
      Complex.norm_real, Real.norm_eq_abs]
  have htail : 0 ≤ (4*r^2)^⌊h⌋₊/(Nat.factorial (2*⌊h⌋₊) : ℝ) := by positivity
  rw [← hreal]
  rw [hT,hW] at hp
  exact rescale_pair_bound hβ (by linarith) hh (norm_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (norm_nonneg _) htail hU hVn hEn hEs hp

end SigmaModel.ScreenDecrease

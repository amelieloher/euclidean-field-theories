module

public import SigmaModel.Proofs.Grad.VelocityExpansion.LocalExpansion

/-!
# Local pair expansion for GradVelocityExpansion
P2:L3376–3379. Move both readouts to the scale at the first site, retaining the distance loss.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GradVelocityExpansion

open Bg Grad Stiff Compact GradVelocityPositiveForms

noncomputable section

variable {g : Grid} {d : ℕ}
variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
  {w : g.Y → Amb (d+1)} {r : EuclidCoords g.X d → EuclidCoords g.X d} {α δ K : ℝ}

abbrev pre (D : ConditionalData g d) (V : Config g.Y (d+1)) := g.predict D.φ D.incoming.K V

private theorem LocalData.readout_linear [IsProbabilityMeasure (law D V E)]
    (h : LocalData D V E w r α δ K) (x : g.X) :
    MomentBound (law D V E) 4 (fun z => D.q V E z x-pre D V x-ambientCoord E x z)
      (2*K*localScale D α V x^2) := by
  have hp := (MomentBound.const (μ := law D V E) 4 (by norm_num)
    (D.pred V x-pre D V x)).mono (h.height x)
  have hh := (h.readout x).linear.add hp (by norm_num)
  refine (hh.congr (ae_of_all _ fun z => ?_)).mono ?_
  · change D.q V E z x-pre D V x-ambientCoord E x z =
      D.q V E z x-D.pred V x-ambientCoord E x z+(D.pred V x-pre D V x)
    abel
  · ring_nf
    exact le_rfl

private theorem LocalData.pair_readouts [IsProbabilityMeasure (law D V E)]
    (h : LocalData D V E w r α δ K) (x y : g.X) :
    let l := localScale D α V x
    let G := fineRate δ x y
    let s := fun z => D.q V E z y-D.q V E z x
    let Z := fun z => ambientCoord E y z-ambientCoord E x z
    let a := pre D V y-pre D V x
    MomentBound (law D V E) 4 s (7*K*G*l) ∧
    MomentBound (law D V E) 4 (fun z => a+Z z) (3*K*G*l) ∧
    MomentBound (law D V E) 4 (fun z => s z-(a+Z z)) (4*K*G^2*l^2) ∧
    ‖∫ z, Z z ∂law D V E‖ ≤ 2*K*G^3*l^3 := by
  intro l G s Z a
  set l' := localScale D α V y
  have hl := h.scale_nonneg x
  have hl' := h.scale_nonneg y
  have hl1 := h.small x
  have hl1' := h.small y
  have hK : 0 ≤ K := by linarith [h.constant_ge_one]
  have hG : 1 ≤ G := h.rate_one x y
  have hsh : l' ≤ G*l := h.scale_shift x y
  have hlG : l ≤ G*l := le_mul_of_one_le_left hl hG
  have ha : ‖a‖ ≤ K*G*l := h.predicted x y
  have hZ := ((h.readout y).ambient.sub (h.readout x).ambient (by norm_num)).mono (show
    K*l'+K*l ≤ 2*K*G*l by nlinarith only [mul_le_mul_of_nonneg_left hsh hK,
      mul_le_mul_of_nonneg_left hlG hK])
  have hT := (MomentBound.const (μ := law D V E) 4 (by norm_num) a).mono ha
  have hmodel : MomentBound (law D V E) 4 (fun z => a+Z z) (3*K*G*l) :=
    (hT.add hZ (by norm_num)).mono (by ring_nf; exact le_rfl)
  have hd := (h.readout_linear y).sub (h.readout_linear x) (by norm_num)
  have hdiff : MomentBound (law D V E) 4 (fun z => s z-(a+Z z)) (2*K*l'^2+2*K*l^2) := by
    refine hd.congr (ae_of_all _ fun z => ?_)
    dsimp [s, a, Z]
    abel
  refine ⟨?_, hmodel, hdiff.mono ?_, ?_⟩
  · have hh := hdiff.add hmodel (by norm_num)
    refine (hh.congr (ae_of_all _ fun z => (sub_add_cancel _ _).symm)).mono ?_
    have h₁ := (pow_le_pow_of_le_one hl hl1 (show (1 : ℕ) ≤ 2 by decide))
    have h₂ := (pow_le_pow_of_le_one hl' hl1' (show (1 : ℕ) ≤ 2 by decide))
    rw [pow_one] at h₁ h₂
    nlinarith only [mul_le_mul_of_nonneg_left (h₁.trans hlG) (show 0 ≤ 2*K by positivity),
      mul_le_mul_of_nonneg_left (h₂.trans hsh) (show 0 ≤ 2*K by positivity)]
  · have h₁ := pow_le_pow_left₀ hl hlG 2
    have h₂ := pow_le_pow_left₀ hl' hsh 2
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*K by positivity),
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*K by positivity)]
  · have hi (i : g.X) : Integrable (ambientCoord E i) (law D V E) :=
      ((h.readout i).ambient.lower (p := 2) (by norm_num)).mem.integrable (by norm_num)
    dsimp [Z]
    rw [integral_sub (hi y) (hi x)]
    refine (norm_sub_le _ _).trans ?_
    have h₁ := (h.readout x).coordinateMean
    have h₂ := (h.readout y).coordinateMean
    have h₃ := pow_le_pow_left₀ hl hlG 3
    have h₄ := pow_le_pow_left₀ hl' hsh 3
    nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_left h₃ hK,
      mul_le_mul_of_nonneg_left h₄ hK]

private theorem LocalData.pair_covariance_test (h : LocalData D V E w r α δ K) (x y : g.X)
    (i j : g.X) (hi : i = x ∨ i = y) (hj : j = x ∨ j = y) (hij : fineRate δ i j ≤ fineRate δ x y)
    (s : Amb (d+1)) (hs : ‖s‖ ≤ 1) :
    |(∫ z, inner ℝ s (ambientCoord E i z) * inner ℝ s (ambientCoord E j z) ∂law D V E) -
      coefficient D i j * inner ℝ s (spinProj (V (g.index x) : Amb (d+1)) s)| ≤
      (K+4*K^2)*(fineRate δ x y)^4*localScale D α V x^3 := by
  set G := fineRate δ x y
  set l := localScale D α V x
  have hG := h.rate_one x y
  have hG0 : 0 ≤ G := by linarith
  have hl := h.scale_nonneg x
  have hK : 0 ≤ K := by linarith [h.constant_ge_one]
  have hG' (i : g.X) (hi : i = x ∨ i = y) : fineRate δ x i ≤ G := by
    rcases hi with rfl | rfl
    · rw [show fineRate δ i i = 1 by simp [fineRate, siteDist]]
      exact hG
    · exact le_rfl
  have hL (i : g.X) (hi : i = x ∨ i = y) : localScale D α V i ≤ G*l :=
    (h.scale_shift x i).trans (mul_le_mul_of_nonneg_right (hG' i hi) hl)
  have hl' := h.scale_nonneg i
  let a : Sph (d+1) := ⟨D.pred V i, mem_sphere_zero_iff_norm.mpr (h.frame i).1⟩
  let b : Sph (d+1) := ⟨D.pred V j, mem_sphere_zero_iff_norm.mpr (h.frame j).1⟩
  let e := V (g.index x)
  have hp (k : g.X) (hk : k = x ∨ k = y) : ‖D.pred V k-(e : Amb (d+1))‖ ≤ K*G*l :=
    (h.pole x k).trans (by have := hG' k hk; gcongr)
  have hc : |coefficient D i j| ≤ K*G^2*l^2 := by
    refine (h.coefficient_bound i j).trans ?_
    have hh := pow_le_pow_left₀ hl' (hL i hi) 2
    nlinarith only [mul_le_mul_of_nonneg_left hh hK]
  have hc' : K/(d+1 : ℝ) ≤ K :=
    div_le_self hK (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  have hcov : K/(d+1 : ℝ)*fineRate δ i j*localScale D α V i^4 ≤ K*G^4*l^3 := by
    have hl4 := pow_le_pow_of_le_one hl' (h.small i) (show (3 : ℕ) ≤ 4 by decide)
    have hh := hl4.trans (pow_le_pow_left₀ hl' (hL i hi) 3)
    calc
      _ ≤ K*G*(G*l)^3 := by gcongr
      _ = _ := by ring
  have hal : 2 * |coefficient D i j| * (‖(a : Amb (d+1))-e‖+‖(b : Amb (d+1))-e‖) ≤
      4*K^2*G^4*l^3 := by
    have h₁ : ‖(a : Amb (d+1))-e‖ ≤ K*G*l := hp i hi
    have h₂ : ‖(b : Amb (d+1))-e‖ ≤ K*G*l := hp j hj
    calc
      _ ≤ 2*(K*G^2*l^2)*(K*G*l+K*G*l) := by gcongr
      _ = 4*K^2*G^3*l^3 := by ring
      _ ≤ _ := by
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hG (by decide)) (show 0 ≤ 4*K^2 by positivity)) (by positivity))
  have hh := align_covariance (a := a) (b := b) (e := e) (h.covariance i j) s s hs hs
  exact hh.trans ((add_le_add hcov hal).trans_eq (by ring))

private theorem LocalData.pair_covariance [IsProbabilityMeasure (law D V E)]
    (h : LocalData D V E w r α δ K) (x y : g.X) (s : Amb (d+1)) :
    let Z := fun z => ambientCoord E y z-ambientCoord E x z
    let c := coefficient D x x+coefficient D y y-2*coefficient D x y
    |(∫ z, inner ℝ s (Z z)^2 ∂law D V E)-c*inner ℝ s (spinProj (V (g.index x) : Amb (d+1)) s)| ≤
      4*(K+4*K^2)*(fineRate δ x y)^4*localScale D α V x^3*‖s‖^2 := by
  intro Z c
  let e := V (g.index x)
  have hg := h.rate_one x y
  have hdiag (i : g.X) : fineRate δ i i ≤ fineRate δ x y := by
    rw [show fineRate δ i i = 1 by simp [fineRate, siteDist]]
    exact hg
  have hm (i : g.X) := ((h.readout i).ambient.lower (p := 2) (by norm_num)).mem
  let J := (K+4*K^2)*(fineRate δ x y)^4*localScale D α V x^3
  refine (square_covariance_rescale (μ := law D V E) (Z := Z) (J := projection e)
    (c := c) (E := 4*J) (fun t ht => ?_) s).trans_eq (by dsimp [J]; ring)
  have h₁ := h.pair_covariance_test x y x x (Or.inl rfl) (Or.inl rfl) (hdiag _)
  have h₂ := h.pair_covariance_test x y y y (Or.inr rfl) (Or.inr rfl) (hdiag _)
  have h₃ := h.pair_covariance_test x y x y (Or.inl rfl) (Or.inr rfl) le_rfl
  simp only [← pow_two] at h₁ h₂
  have he := difference_covariance (μ := law D V E) (e := (e : Amb (d+1)))
    (E₁ := J) (E₂ := J) (E₃ := J) (hm x) (hm y) h₁ h₂ h₃ t ht
  exact he.trans_eq (show J+J+2*J = 4*J by ring)

def pairErrorConstant (d : ℕ) (K : ℝ) : ℝ :=
  16*(2+2*velocityConstant K)*velocityConstant K*(7*K)^2 +
    80*K^2 + 8*K^2 + (d+2 : ℝ)*4*(K+4*K^2)

theorem pairErrorConstant_pos (d : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    0 < pairErrorConstant d K := by
  unfold pairErrorConstant velocityConstant
  positivity

theorem LocalData.pair [IsProbabilityMeasure (law D V E)]
    (h : LocalData D V E w r α δ K) (x y : g.X) :
    Integrable (fun z => area (liftVelocity D V E w r z x) (D.q V E z y-D.q V E z x))
      (law D V E) ∧
    |(∫ z, area (liftVelocity D V E w r z x) (D.q V E z y-D.q V E z x) ∂law D V E) -
      (area (w (g.index x)) (pre D V y-pre D V x) +
        (d-1 : ℝ)*‖w (g.index x)‖^2*
          (coefficient D x x+coefficient D y y-2*coefficient D x y))| ≤
      pairErrorConstant d K*(fineRate δ x y)^4*gradError D α V w x := by
  set l := localScale D α V x
  set U := gradU D α V w x
  let u := w (g.index x)
  set m := ‖u‖
  set G := fineRate δ x y
  set C := velocityConstant K
  let v := fun z => liftVelocity D V E w r z x
  let s := fun z => D.q V E z y-D.q V E z x
  let Z := fun z => ambientCoord E y z-ambientCoord E x z
  let a := pre D V y-pre D V x
  let c := coefficient D x x+coefficient D y y-2*coefficient D x y
  obtain ⟨hs, hmod, hdiff, hmean⟩ := h.pair_readouts x y
  have hv := h.velocity_lp x
  have hvu := h.velocity_close x
  have ha : ‖a‖ ≤ K*G*l := h.predicted x y
  have hz : MemLp Z 2 (law D V E) :=
    ((h.readout y).ambient.lower (p := 2) (by norm_num)).mem.sub
      ((h.readout x).ambient.lower (p := 2) (by norm_num)).mem
  have h₁ := integral_area_sub_left u hv hvu hs
  have h₂ := integral_area_sub_right u hs.mem hmod.mem (hs.lower (p := 2) (by norm_num))
    (hmod.lower (p := 2) (by norm_num)) (hdiff.lower (p := 2) (by norm_num))
  have h₃ := integral_area_translate hz u a
  have h₄ := area_covariance hz (Tools.spin_norm (V (g.index x))) (h.tangent (g.index x))
    (h.pair_covariance x y)
  refine ⟨integrable_area hv.mem hs.mem, ?_⟩
  let J := ∫ z, area (v z) (s z) ∂law D V E
  let J₁ := ∫ z, area u (s z) ∂law D V E
  let J₂ := ∫ z, area u (a+Z z) ∂law D V E
  let J₃ := area u a+∫ z, area u (Z z) ∂law D V E
  let J₄ := area u a+(d-1 : ℝ)*m^2*c
  change |J-J₄| ≤ _
  have hJ : |J-J₄| ≤ |J-J₁|+|J₁-J₂|+|J₂-J₃|+|J₃-J₄| :=
    ((abs_sub_le J J₁ J₄).trans (add_le_add_right ((abs_sub_le J₁ J₂ J₄).trans
      (add_le_add_right (abs_sub_le J₂ J₃ J₄) _)) _)).trans_eq (by ring)
  have h4 : |J₃-J₄| ≤ ((d : ℝ)+2)*(4*(K+4*K^2)*G^4*l^3)*m^2 := by
    have e : J₃-J₄ = (∫ z, area u (Z z) ∂law D V E)-(d-1 : ℝ)*c*m^2 := by
      dsimp [J₃, J₄]
      ring
    rw [e]
    exact h₄
  have hl : 0 ≤ l := h.scale_nonneg x
  have hG : 1 ≤ G := h.rate_one x y
  have hK : 0 ≤ K := by linarith [h.constant_ge_one]
  have hC : 0 ≤ C := by dsimp [C, velocityConstant]; positivity
  have hU : 0 ≤ U := by dsimp [U, gradU, gradB]; positivity
  have he : l^3*m^2 ≤ gradError D α V w x := le_add_of_nonneg_left (sq_nonneg _)
  have hprod := h.local_product x
  have h1 : |J-J₁| ≤
      (16*(2+2*C)*C*(7*K)^2)*G^4*gradError D α V w x := by
    have hh : m+2*C*U+m ≤ (2+2*C)*(m+U) := by
      nlinarith only [mul_nonneg (show 0 ≤ 2*C by positivity) (norm_nonneg u), hU]
    refine h₁.trans ?_
    calc
      _ ≤ 2*((2+2*C)*(m+U))*(2*C*U)*(7*K*G*l)^2 := by gcongr
      _ = (4*(2+2*C)*C*(7*K)^2)*G^2*(l^2*U*(m+U)) := by ring
      _ ≤ (4*(2+2*C)*C*(7*K)^2)*G^4*(4*gradError D α V w x) := by
        gcongr
        norm_num
      _ = _ := by ring
  have h2 : |J₁-J₂| ≤ 80*K^2*G^4*gradError D α V w x := by
    refine h₂.trans ?_
    calc
      _ = 80*K^2*G^3*(l^3*m^2) := by ring
      _ ≤ _ := by
        gcongr
        norm_num
  have h3 : |J₂-J₃| ≤ 8*K^2*G^4*gradError D α V w x := by
    refine h₃.trans ?_
    calc
      _ ≤ 4*m^2*(K*G*l)*(2*K*G^3*l^3) := by gcongr
      _ = 8*K^2*G^4*(l^4*m^2) := by ring
      _ ≤ _ := by
        gcongr
        exact (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hl (h.small x) (by decide)) (sq_nonneg _)).trans he
  have h4' : |J₃-J₄| ≤ (d+2 : ℝ)*4*(K+4*K^2)*G^4*gradError D α V w x := by
    refine h4.trans ?_
    calc _ = (d+2 : ℝ)*4*(K+4*K^2)*G^4*(l^3*m^2) := by ring
         _ ≤ _ := by gcongr
  exact hJ.trans ((add_le_add (add_le_add (add_le_add h1 h2) h3) h4').trans_eq
    (by dsimp [pairErrorConstant, C]; ring))

end
end SigmaModel.GradVelocityExpansion

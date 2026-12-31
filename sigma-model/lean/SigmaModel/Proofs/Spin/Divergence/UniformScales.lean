module

public import SigmaModel.Proofs.Spin.Divergence.ScaleArithmetic

/-!
# Uniform slice budget
L3305–L3317 and L3364–L3371. Choose one strength threshold for the
geometric margin, cutoff derivatives, weighted inverse and boundary strip.
-/

public section

open Filter
open scoped RealInnerProductSpace Topology

namespace SigmaModel.SpinDivergence

open Bg SpinOutput SpinPredictionBounds
noncomputable section

/-- Simultaneous scalar estimates, uniform in the realized level and test. -/
theorem uniform_slice_scales (n L : ℕ) [NeZero L] (hn : 3 ≤ n)
    (C : TransferConstants n) (a M P₁ : ℝ) (d : ℕ)
    (ha : 1 ≤ a) (hM : 0 < M) (hP₁ : 0 < P₁) :
    ∃ (B : ℝ) (J : ℕ), 1 < B ∧ ∀ b σ : ℝ, B ≤ b →
      1+Real.log b/2 ≤ σ → σ ≤ 2*(1+Real.log b) →
      let r := spinRadius a b
      let X := spinAux L r
      3 ≤ σ ∧ 1 ≤ Real.log b ∧ (24 : ℝ)*r ≤ b ∧
      (Fintype.card (X.Grp 0 × RotPlane n):ℝ)*b^(-M-4) ≤ b^(-M) ∧
      ∀ (o : Lattice) (D : SpinAuxiliary L r n), D.b = b → D.σ = σ →
        SliceScales C D ⌈σ^6⌉₊ (P₁*b*σ^d) (b^(-M)) J o := by
  obtain ⟨N,hN,hcard⟩ := auxiliary_cardinality a ha L n
  let E := a*(2^10+1)+1
  let E₁ := (2*E+1)^2
  let N₁ : ℝ := Fintype.card (RotPlane n)
  let H := N*N₁*C.Cspatial*E₁*50*P₁
  let c := C.α/(28*4^6)
  have hC := C.Cspatial_nonneg
  have hE : 0 < E := by dsimp only [E]; positivity
  have hH : 0 ≤ H := by dsimp only [H,E₁,N₁]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity [C.α_pos]
  obtain ⟨B₀,hB₀,htail⟩ := superpolynomial_tail (M := M) hc
    (show 0 < max 1 (H*2^(52+d)) by positivity) (52+d)
  let J := 2*⌈M⌉₊+4
  have hev : ∀ᶠ b : ℝ in atTop, B₀ ≤ b ∧ 2 ≤ b ∧ 1 ≤ Real.log b ∧
      ∀ σ : ℝ, 1+Real.log b/2 ≤ σ → σ ≤ 2*(1+Real.log b) →
        max (16*4^10+3) (144*E+1) ≤ σ ∧
        (24*E)*spinNoise b*σ^10 ≤ 1 ∧
        (C.Ccut*N*C.Cinv*E₁)*spinNoise b*σ^40 ≤ 1 ∧
        (C.Cspatial*E₁)*spinNoise b*σ^20 ≤ 1 ∧
        (N*N₁)*spinNoise b*σ^20 ≤ 1 := by
    filter_upwards [eventually_ge_atTop B₀,eventually_ge_atTop 2,
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventual_sigma_ge (max (16*4^10+3) (144*E+1)),
      eventual_poly_noise 10 (24*E) (by positivity),
      eventual_poly_noise 40 (C.Ccut*N*C.Cinv*E₁) (by positivity [C.Ccut_pos,C.Cinv_nonneg]),
      eventual_poly_noise 20 (C.Cspatial*E₁) (by positivity),
      eventual_poly_noise 20 (N*N₁) (by positivity)] with b h₀ h₂ hl hs h₁ h₄ h₂₀ hN₀
    refine ⟨h₀,h₂,hl,fun σ hlower hupper => ?_⟩
    have hσ : 0 ≤ σ := by linarith
    exact ⟨hs σ hlower,h₁ σ hσ hupper,h₄ σ hσ hupper,h₂₀ σ hσ hupper,hN₀ σ hσ hupper⟩
  obtain ⟨B,hB⟩ := eventually_atTop.mp hev
  refine ⟨max B 2,J,by linarith [le_max_right B (2:ℝ)],?_⟩
  intro b σ hb hs hu r X
  obtain ⟨hb₀,hb₂,hl,h⟩ := hB b ((le_max_left _ _).trans hb)
  obtain ⟨hσ,h₁,h₄,h₂₀,hN₀⟩ := h σ hs hu
  have hσ₃ : 3 ≤ σ := by linarith only [(le_max_left (16*4^10+3) (144*E+1)).trans hσ]
  have hσ₁ : 1 ≤ σ := by linarith only [hσ₃]
  have hbpos : 0 < b := by linarith only [hb₂]
  have hγ := noise_pos hbpos
  have hγ₁ : spinNoise b ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
  have hγb : spinNoise b*b ≥ 1 := by
    have hh := noise_sq hbpos
    have he : spinNoise b*(spinNoise b*b) = 1 := by
      rw [← mul_assoc,← pow_two,hh,inv_mul_cancel₀ hbpos.ne']
    exact he.symm.le.trans (mul_le_of_le_one_left (mul_nonneg hγ.le hbpos.le) hγ₁)
  obtain ⟨hr₀,hr₁⟩ := radius_scale_bounds a b σ ha (by linarith) hσ₁ (by linarith)
  have hr : 0 < r := by
    have hh : (0:ℝ) < r := (pow_pos (by linarith : 0 < Real.log b) 10).trans_le hr₀
    exact_mod_cast hh
  have hR : (⌈σ^6⌉₊ : ℝ) ≤ 2*σ^6 := by
    linarith [(Nat.ceil_lt_add_one (pow_nonneg (by linarith : 0 ≤ σ) 6)).le,
      one_le_pow₀ hσ₁ (n := 6)]
  have hRr : 8*⌈σ^6⌉₊ ≤ r := by
    have hlog : σ ≤ 4*Real.log b := by linarith
    have hp := pow_le_pow_left₀ (by linarith : 0 ≤ σ) hlog 10
    rw [mul_pow] at hp
    have hh : 16*4^10 ≤ σ^4 :=
      (by linarith [(le_max_left (16*4^10+3) (144*E+1)).trans hσ] : 16*4^10 ≤ σ).trans
        (by simpa using pow_le_pow_right₀ hσ₁ (show 1 ≤ 4 by decide))
    have hh' := mul_le_mul_of_nonneg_right hh (pow_nonneg (by linarith : 0 ≤ σ) 6)
    have h8 : (8:ℝ)*(⌈σ^6⌉₊ : ℝ) ≤ r := by nlinarith only [hp,hh',hr₀,hR]
    exact_mod_cast h8
  have hlong : (24:ℝ)*r ≤ b := by
    apply le_of_mul_le_mul_left _ hγ
    calc
      _ ≤ (24*E)*spinNoise b*σ^10 := by linarith only [mul_le_mul_of_nonneg_right hr₁ hγ.le]
      _ ≤ 1 := h₁
      _ ≤ _ := hγb
  have hNaux : (Fintype.card (X.Grp 0):ℝ) ≤ N*σ^20 := by
    have h := (hcard b σ (by linarith) hσ₁ (by linarith)).1
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h
    exact (le_mul_of_one_le_right (by positivity)
      (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))).trans h
  have hNprod : (Fintype.card (X.Grp 0 × RotPlane n):ℝ) ≤ b := by
    rw [Fintype.card_prod,Nat.cast_mul]
    apply le_of_mul_le_mul_left _ hγ
    calc
      _ ≤ (N*N₁)*spinNoise b*σ^20 := by
        dsimp only [N₁]
        linarith only [mul_le_mul_of_nonneg_right hNaux
          (mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) (Fintype.card (RotPlane n))))]
      _ ≤ 1 := hN₀
      _ ≤ _ := hγb
  have hcnt : (Fintype.card (X.Grp 0 × RotPlane n):ℝ)*b^(-M-4) ≤ b^(-M) := by
    calc
      _ ≤ b*b^(-M-4) := mul_le_mul_of_nonneg_right hNprod (Real.rpow_nonneg hbpos.le _)
      _ = b^(1:ℝ)*b^(-M-4) := by rw [Real.rpow_one]
      _ = b^(-M-3) := by rw [← Real.rpow_add hbpos]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  refine ⟨hσ₃,hl,hlong,hcnt,fun o D hDb hDσ => ?_⟩
  have hS : (Fintype.card (spinWindow o r):ℝ) ≤ E₁*σ^20 := by
    rw [Fintype.card_coe,spin_window_card]
    push_cast
    rw [show E₁*σ^20 = ((2*E+1)*σ^10)^2 by dsimp only [E₁]; ring]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hr₁,one_le_pow₀ hσ₁ (n := 10)]
  have hP : (2*(⌈σ^6⌉₊ : ℝ)+1)^2 ≤ 25*σ^12 := by
    rw [show (25:ℝ)*σ^12 = (5*σ^6)^2 by ring]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hR,one_le_pow₀ hσ₁ (n := 6)]
  refine ⟨hr,hRr,?_,?_,?_,?_,?_⟩
  · rw [hDb,hDσ]
    have hl₂ : Real.log b^2 ≤ (2*σ)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have h₁ : 2*(6*r:ℕ)*(3*Real.log b^2)+Real.log b/3 ≤ (144*E+1)*σ^12 := by
      push_cast
      have hh := mul_le_mul (by linarith [hr₁] : 2*6*(r:ℝ) ≤ 12*E*σ^10)
        (by linarith [hl₂] : 3*Real.log b^2 ≤ 12*σ^2) (by positivity) (by positivity)
      have hh' : σ ≤ σ^12 := by simpa using pow_le_pow_right₀ hσ₁ (show 1 ≤ 12 by decide)
      nlinarith only [hh,hh',show Real.log b/3 ≤ σ by linarith only [hs,hl]]
    refine h₁.trans ?_
    have hh : 144*E+1 ≤ σ^4 := (le_max_right _ _ |>.trans hσ).trans
      (by simpa using pow_le_pow_right₀ hσ₁ (show 1 ≤ 4 by decide))
    calc
      _ ≤ σ^4*σ^12 := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by ring
  · rw [hDb]
    calc
      _ ≤ C.Ccut*(N*σ^20)*C.Cinv*spinNoise b*(E₁*σ^20) := by
        gcongr <;> positivity [C.Ccut_pos,C.Cinv_nonneg]
      _ = _ := by ring
      _ ≤ _ := h₄
  · rw [hDb]
    calc
      _ ≤ C.Cspatial*spinNoise b*(E₁*σ^20) := by
        gcongr
        exact pow_le_of_le_one hγ.le hγ₁ (by decide : 2 ≠ 0)
      _ = _ := by ring
      _ ≤ _ := h₂₀
  · rw [hDb,hDσ]
    calc
      _ ≤ (N*σ^20)*N₁*(C.Cspatial*spinNoise b^2*(E₁*σ^20)*
          Real.exp (-c*Real.log b^(3/2:ℝ))*(2*(25*σ^12*(P₁*b*σ^d)))) := by
        gcongr
        exact Real.exp_le_exp.mp (strip_exponential ha hl (by linarith) hu C.α_pos)
      _ ≤ _ := strip_polynomial_budget N N₁ C.Cspatial E₁ P₁ b σ c M d hbpos
        (by linarith) hu hH (htail b hb₀)
  · rw [hDb]
    exact residual_power M b hM hb₂

end

end SigmaModel.SpinDivergence



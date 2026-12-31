module

public import SigmaModel.Proofs.Pin.Leading.ChartSource
public import SigmaModel.Proofs.Pin.Leading.AssemblyEstimates

/-! PinTensorLeading, L4474–L4487. The common-frame error at a fixed chart point
is carried through its true two-index differential. -/

public section

namespace SigmaModel.PinLeading

open Bg LiftVelocity LiftInverseSource LiftFlatScore
open scoped Matrix Matrix.Norms.Elementwise

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem box50_input (p : D.CommonCoords) (hp : p ∈ D.commonBox 50) :
    ‖p.2‖ ≤ Real.log D.strength ^ (50 : ℕ) := by
  have h := hp.2
  rwa [show (50:ℝ) = (↑(50:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h

theorem box50_le55 (p : D.CommonCoords) (hs : 1 ≤ Real.log D.strength)
    (hp : p ∈ D.commonBox 50) : p ∈ D.commonBox 55 := by
  refine ⟨hp.1,(box50_input D p hp).trans ?_⟩
  rw [show (55:ℝ) = (↑(55:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact pow_le_pow_right₀ hs (by decide)

theorem read_data (e : Sph n) (p : D.CommonCoords)
    (hs : 1 ≤ Real.log D.strength) (hg : 0 < spinNoise D.strength)
    (hsmall : spinNoise D.strength * n * Real.log D.strength^55 ≤ 1/2)
    (hclip : (n:ℝ)*Real.log D.strength^55 ≤ Real.log D.strength^60)
    (hp : p ∈ D.commonBox 50) : ReadData D e p := by
  have hpn := box_norm D hs (box50_le55 D p hs hp)
  refine ⟨by linarith,hg,?_,?_,?_⟩
  · intro i
    rw [norm_smul,Real.norm_of_nonneg hg.le]
    have h := (site_norm_le p.1 i).trans
      (mul_le_mul_of_nonneg_left ((le_max_left ‖p.1‖ ‖p.2‖).trans hpn) (Nat.cast_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_left h hg.le]
  · intro i
    rw [norm_smul,Real.norm_of_nonneg hg.le]
    have h := (site_norm_le p.2 i).trans
      (mul_le_mul_of_nonneg_left ((le_max_right ‖p.1‖ ‖p.2‖).trans hpn) (Nat.cast_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_left h hg.le]
  · exact fun i => ((site_norm_le p.2 i).trans
      (mul_le_mul_of_nonneg_left ((le_max_right ‖p.1‖ ‖p.2‖).trans hpn)
        (Nat.cast_nonneg _))).trans hclip

theorem recovered_box (e : Sph n) (p : D.CommonCoords) (hread : ReadData D e p)
    (hn : (n:ℝ) ≤ Real.log D.strength) (hp : p ∈ D.commonBox 50) :
    let V := (D.commonRead e p).2
    let q := (D.commonRead e p).1
    let Q := D.chart.commonFrame e V
    ‖Qᵀ *ᵥ D.chart.coordinates q V‖ ≤ Real.log D.strength ^ (51:ℝ) := by
  dsimp only
  refine (projected_coordinate_norm D e p hread).trans ?_
  rw [show (51:ℝ) = (↑(51:ℕ):ℝ) by norm_num,Real.rpow_natCast,pow_succ]
  calc
    _ ≤ n*Real.log D.strength^50 :=
      mul_le_mul_of_nonneg_left (box50_input D p hp) (Nat.cast_nonneg _)
    _ ≤ _ := by rw [mul_comm]; gcongr

theorem affine_local (e : Sph n) (S : PinSource ((liftAux L D.strength).Grp 1) n)
    (w : D.OutputCoord → ℝ) (hw : ‖w‖ ≤ Real.log D.strength^45)
    (hs : 1 ≤ Real.log D.strength)
    (u v : D.InputCoord → ℝ) (M : Matrix D.InputCoord D.InputCoord ℝ)
    (N : Matrix D.InputCoord D.OutputCoord ℝ) (K : ℝ)
    (h : ∀ p ∈ D.commonBox 55,
      ‖commonPinSource D e S p.1 p.2 -
        ((spinNoise D.strength)⁻¹ • u + v + M *ᵥ p.2 + N *ᵥ p.1)‖ ≤ K) :
    ∀ z, ‖z‖ ≤ Real.log D.strength ^ (55:ℝ) → ∀ i,
      |commonPinSource D e S w z i - commonPinSource D e S w 0 i - (M *ᵥ z) i| ≤
        2*K := by
  let a := (spinNoise D.strength)⁻¹ • u + v + N *ᵥ w
  have hlocal (z : D.InputCoord → ℝ) (hz : ‖z‖ ≤ Real.log D.strength ^ (55:ℝ)) :
      ‖commonPinSource D e S w z - (a + M *ᵥ z)‖ ≤ K := by
    have hh := h (w,z) ⟨hw,hz⟩
    convert hh using 1
    · congr 1
      funext i
      simp only [a]
      ring
  have h0 : ‖commonPinSource D e S w 0 - a‖ ≤ K := by
    simpa only [Matrix.mulVec_zero,add_zero] using
      hlocal 0 (by rw [norm_zero]; positivity)
  exact fun z hz i => affine_centered _ M a z K (hlocal z hz) h0 i

theorem wedge_error (P P₀ M T : Matrix D.InputCoord D.InputCoord ℝ) (K₀ Kg Ku : ℝ)
    (r dg : ℕ) (hK₀ : 0 < K₀) (hKg : 1 ≤ Kg) (hKu : 0 < Ku)
    (hs : 1 ≤ Real.log D.strength) (hg : 0 < spinNoise D.strength)
    (hg₁ : spinNoise D.strength ≤ 1) (hg₂ : spinNoise D.strength^2 = D.strength⁻¹)
    (hcard : (Fintype.card D.InputCoord : ℝ) ≤ Kg*Real.log D.strength^80)
    (hM : ∀ i j, |M i j| ≤ K₀)
    (hPQ : ∀ i j, |P i j - P₀ i j| ≤ D.strength⁻¹*Kg*Real.log D.strength^dg)
    (hT : ∀ i j, |T i j - ((P*Mᵀ) i j - (M*P) i j)/2| ≤
      Ku*Real.log D.strength^r*spinNoise D.strength) :
    ∀ i j, |T i j - ((P₀*Mᵀ) i j - (M*P₀) i j)/2| ≤
      (Ku+K₀*Kg^2)*spinNoise D.strength*Real.log D.strength^(max r (max (dg+80) 55)) := by
  intro i j
  let s := Real.log D.strength
  let g := spinNoise D.strength
  let r' := max r (max (dg+80) 55)
  have hE : 0 ≤ D.strength⁻¹*Kg*s^dg := by rw [← hg₂]; positivity
  have hcmp := covariance_wedge_error P P₀ M K₀ _ hK₀.le hE hM hPQ i j
  have hc' : |((P*Mᵀ) i j - (M*P) i j)/2 - ((P₀*Mᵀ) i j - (M*P₀) i j)/2| ≤
      K₀*Kg^2*g*s^r' := by
    refine hcmp.trans ?_
    calc
      _ ≤ (Kg*s^80)*K₀*(D.strength⁻¹*Kg*s^dg) := by gcongr
      _ = K₀*Kg^2*g^2*s^(dg+80) := by rw [show g^2 = D.strength⁻¹ from hg₂,pow_add]; ring
      _ ≤ _ := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left
            (by rw [pow_two]; exact mul_le_of_le_one_right hg.le hg₁) (by positivity)
        · exact pow_le_pow_right₀ hs ((le_max_left _ _).trans (le_max_right _ _))
        · positivity
        · positivity
  rw [show T i j - ((P₀*Mᵀ) i j - (M*P₀) i j)/2 =
    (T i j - ((P*Mᵀ) i j - (M*P) i j)/2) +
    (((P*Mᵀ) i j - (M*P) i j)/2 - ((P₀*Mᵀ) i j - (M*P₀) i j)/2) by ring]
  have hT' : |T i j - ((P*Mᵀ) i j - (M*P) i j)/2| ≤ Ku*g*s^r' := by
    refine (hT i j).trans ?_
    calc
      _ ≤ Ku*s^r'*g := by gcongr; exact le_max_left _ _
      _ = Ku*g*s^r' := by ring
  exact (abs_add_le _ _).trans ((add_le_add hT' hc').trans (by
    change _ ≤ (Ku+K₀*Kg^2)*g*s^r'
    ring_nf
    exact le_rfl))

end

end SigmaModel.PinLeading

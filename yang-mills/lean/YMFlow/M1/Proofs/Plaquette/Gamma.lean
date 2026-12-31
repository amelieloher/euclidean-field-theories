module

public import YMFlow.M1.Proofs.Plaquette.Good
public import YMFlow.M1.Statements.Local
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.Poly.Poly01
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart09
import YMFlow.Lib.Torus.PA1
import YMFlow.Lib.Torus.PH1
import YMFlow.Lib.Torus.Torus02

/-!
# Plaquette, helper: the last claim, `0 < γ_m(0) ≤ C` (note:1967)

`γ_m(0) = Σ_{s,s'} σ_s σ_s' Γ_m(p_s, p_s')` is a quadratic form of `covKernel C_m`, bounded by
`(2π)⁻⁴ C ∫|h|⁻² (Σ|σ_s|)²` uniformly in `m` (`qform_le`). It is the Fourier pairing `⟨f, C_m f⟩` of the
test field `f = curl* 1_p` (`curlCov_eq_fourierPair`, copied from the proof of Maxwell), the least upper
bound of `2⟨f,A⟩ - ⟨A,K_m A⟩` (Statement 4.4); with `A = t f`, `t` small, it is positive.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix

namespace YMFlow.M1.Plaquette

open YMFlow

/-! ## The test field `curl* 1_p` (copied from the proof of Maxwell) -/

/-! ## `curl* 1_p` is a test field -/

theorem isTestField_curlTest (p : Plaq ℤ) : IsTestField (curlTest p) := by
  refine ⟨?_, fun φ => ?_⟩
  · set D : ℝ := ∑ s : Fin 4, (ldist (p.links s) (0, (p.links s).2) : ℝ) with hD
    refine ⟨1, 4 * Real.exp D, one_pos, by positivity, fun e => ?_⟩
    by_cases he : e ∈ Finset.univ.image p.links
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 he
      have h1 : (ldist (p.links s) (0, (p.links s).2) : ℝ) ≤ D :=
        Finset.single_le_sum (f := fun s => (ldist (p.links s) (0, (p.links s).2) : ℝ))
          (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ s)
      have h2 : Real.exp D * Real.exp (-1 * (ldist (p.links s) (0, (p.links s).2) : ℝ)) ≥ 1 := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc |curlTest p (p.links s)| ≤ 4 := Lib.Torus.abs_curlTest_le p _
        _ ≤ 4 * (Real.exp D * Real.exp (-1 * (ldist (p.links s) (0, (p.links s).2) : ℝ))) := by
          linarith
        _ = _ := by ring
    · rw [Lib.Torus.curlTest_support p e he, abs_zero]
      positivity
  · unfold l2inner
    rw [Lib.Torus.tsum_curlTest_mul, ← Lib.Torus.curl_eq_sum]
    have : (⇑(gradFin φ) : Field ℤ ℝ) = grad ⇑φ := by
      funext e'; simp [gradFin, Finsupp.onFinset_apply]
    rw [this, Lib.Poly.curl_grad']

theorem memℓ2_smul_curlTest (p : Plaq ℤ) (t : ℝ) : Memℓ2 (t • curlTest p) := by
  unfold Memℓ2
  refine summable_of_ne_finset_zero (s := Finset.univ.image p.links) fun e he => ?_
  simp [Lib.Torus.curlTest_support p e he]

theorem l2inner_smul_right (f g : Field ℤ ℝ) (t : ℝ) : l2inner f (t • g) = t * l2inner f g := by
  unfold l2inner
  rw [← tsum_mul_left]
  congr 1
  funext e
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem l2inner_smul_left (f g : Field ℤ ℝ) (t : ℝ) : l2inner (t • f) g = t * l2inner f g := by
  unfold l2inner
  rw [← tsum_mul_left]
  congr 1
  funext e
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem act_smul (K : Kern) (f : Field ℤ ℝ) (t : ℝ) : K.act (t • f) = t • K.act f := by
  funext e
  unfold Kern.act
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]
  congr 1
  funext e'
  ring

theorem pair_smul (K : Kern) (f : Field ℤ ℝ) (t : ℝ) :
    K.pair (t • f) (t • f) = t ^ 2 * K.pair f f := by
  unfold Kern.pair
  rw [act_smul, l2inner_smul_left, l2inner_smul_right]
  ring

/-! ## The claim -/

theorem links_inj0 : Function.Injective (plaqJ 0).links := by
  decide

theorem l2inner_curlTest0 : l2inner (curlTest (plaqJ 0)) (curlTest (plaqJ 0)) = 4 := by
  unfold l2inner
  rw [Lib.Torus.tsum_curlTest_mul]
  have h : ∀ s : Fin 4, curlTest (plaqJ 0) ((plaqJ 0).links s) = plaqSign s := by
    intro s
    rw [Lib.Torus.curlTest_apply]
    rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'
      rw [if_neg]
      exact fun h => hs' (links_inj0 h)
    · simp
  simp_rw [h]
  simp [Fin.sum_univ_four, plaqSign]
  norm_num

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem gamma_pos (hL : _root_.YMFlow.Legendre.Stmt) (hK : _root_.YMFlow.Km.Stmt N ε K) (m : ℕ) :
    0 < gammaM K.params m 0 := by
  obtain ⟨η, ν, hη, -, hν, hm⟩ := hK.1 m
  have hcon := hL η hη (Kseq K.params m) (Lib.Misc.legHyp hη hν hm)
  set f := curlTest (plaqJ 0) with hf
  have hγ : gammaM K.params m 0 = fourierPair (Kseq K.params m).transInv f f :=
    Lib.Torus.curlCov_eq_fourierPair _ hcon.2.2.1 _ _
  have hlub := (hcon.2.2.2 f (isTestField_curlTest _)).2
  have key : ∀ t : ℝ, 2 * l2inner f (t • f) - (Kseq K.params m).pair (t • f) (t • f) ≤
      fourierPair (Kseq K.params m).transInv f f := fun t =>
    hlub.1 ⟨⟨t • f, memℓ2_smul_curlTest _ t⟩, rfl⟩
  set P := (Kseq K.params m).pair f f with hP
  set t : ℝ := 4 / (|P| + 1) with ht
  have ht0 : 0 < t := by positivity
  have htP : t * |P| ≤ 4 := by
    rw [ht, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg P]
  have h1 := key t
  rw [l2inner_smul_right, pair_smul, hf, l2inner_curlTest0, ← hf, ← hP] at h1
  rw [hγ]
  have h2 : t ^ 2 * P ≤ t ^ 2 * |P| := mul_le_mul_of_nonneg_left (le_abs_self P) (sq_nonneg t)
  have h3 : t ^ 2 * |P| ≤ 4 * t := by nlinarith
  nlinarith

theorem gamma_le (hL : _root_.YMFlow.Legendre.Stmt) (hK : _root_.YMFlow.Km.Stmt N ε K)
    (hLap : _root_.YMFlow.Facts.LaplacianStmt) :
    ∃ C : ℝ, ∀ m : ℕ, gammaM K.params m 0 ≤ C := by
  obtain ⟨Cq, hCq, hgood⟩ := Lib.SUChart.goodSym_transInv hL hK hLap
  refine ⟨((2 * Real.pi) ^ 4)⁻¹ * (Cq * ∫ k in kbox, (hsq k)⁻¹) * (∑ s : Fin 4, |plaqSign s|) ^ 2,
    fun m => ?_⟩
  have := Lib.SUChart.qform_le (hgood m) hCq.le hLap.2.2.1 (plaqJ 0).links plaqSign
  exact this

theorem partGamma (hL : _root_.YMFlow.Legendre.Stmt) (hK : _root_.YMFlow.Km.Stmt N ε K)
    (hLap : _root_.YMFlow.Facts.LaplacianStmt) : _root_.YMFlow.Plaquette.PartGamma N ε K := by
  obtain ⟨C, hC⟩ := gamma_le hL hK hLap
  exact ⟨C, fun m => ⟨gamma_pos hL hK m, hC m⟩⟩

end YMFlow.M1.Plaquette

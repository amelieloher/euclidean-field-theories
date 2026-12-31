module

public import YMFlow.M1.Proofs.Backstep.Bridge
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.PJ1

/-!
# Backstep, helper: the Gaussian bridge, the estimate

With `n_B = 4(2R+1)⁴`, `r_μ = n_B C r + 1`, `C_0 = C + 1` and
`δ = (n_B r + 1)(C S(c) e^{-c(L_c - 1 - 2bR - 2b)} + C w)`:
`|E[P_X(J^Λ B + Z^Λ)] - E[P(J B + Z)]| ≤ C_G (r_μ + C_0)³ δ + C_G (r_μ + C_0)⁴ e^{-νR}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open MeasureTheory ProbabilityTheory YMFlow

variable {N : ℕ}

theorem jmap_tree (p : BlockParams) (K : Kern) {e : Link ℤ} (he : inTree p.b e) (f : Link ℤ) :
    K.jmap p e f = 0 := by
  unfold Kern.jmap
  refine (tsum_congr fun e' => ?_).trans tsum_zero
  unfold Kern.gamma
  rw [if_pos (Or.inl he), zero_mul]

theorem act_jmap_tree (p : BlockParams) (K : Kern) (B : Field ℤ (Lie N)) {e : Link ℤ}
    (he : inTree p.b e) : (K.jmap p).act B e = 0 := by
  unfold Kern.act
  refine (tsum_congr fun f => ?_).trans tsum_zero
  rw [jmap_tree p K he, zero_smul]

theorem gamma_tree_diag (p : BlockParams) (K : Kern) {e : Link ℤ} (he : inTree p.b e) :
    K.gamma p e e = 0 := by
  unfold Kern.gamma
  rw [if_pos (Or.inl he)]

/-- **The Gaussian bridge.** -/
theorem bridge (hGC : GaussCompare.Stmt N) : ∃ CG : ℝ, 0 < CG ∧
    ∀ (p : BlockParams), 1 ≤ p.b → ∀ {Lc Lf : ℕ+}, (Lf : ℕ) = p.b * Lc →
    ∀ {R : ℕ}, 2 * R + 1 < (Lc : ℕ) →
    ∀ {c C η ν' w : ℝ}, 0 < c → ∀ {Kt Km : Kern},
    Fluctuation.PartI p c C Kt → Fluctuation.PartVI p c C Kt → Fluctuation.PartV p η ν' c C Kt →
    InClass η ν' Km → Fluctuation.PartI p c C Km → 0 ≤ w → (Kt - Km).wnorm ν' ≤ ENNReal.ofReal w →
    (covMatT (N := N) (gammaT p Lc Lf Kt)).PosSemidef →
    ∀ {ν : ℝ}, 0 < ν → ∀ P : Poly N 4, P.wnorm ν ≤ 1 →
    ∀ (B : Field (Torus Lc) (Lie N)), (∀ f, ¬ LinkOfCubeT (0 : Pt (Torus Lc)) R f → B f = 0) →
    ∀ {r : ℝ}, 0 ≤ r → (∀ f, ‖B f‖ ≤ r) →
    |∫ x, (PX P (Lib.Misc.Xset p.b R)).eval (periodic Lf (JLT p Lc Lf Kt B + fieldOfCoord x))
        ∂(multivariateGaussian 0 (covMatT (N := N) (gammaT p Lc Lf Kt))) -
      gaussPolyExpGen P ((Km.jmap p).act (Lib.Misc.boxField R B)) (scalarCov (Km.gamma p))| ≤
      CG * (4 * (2 * R + 1) ^ 4 * C * r + 1 + (C + 1)) ^ 3 *
        ((4 * (2 * R + 1) ^ 4 * r + 1) * (C * Lib.Misc.Sp c *
          Real.exp (-(c * ((Lc : ℕ) - 1 - (2 * p.b * R + 2 * p.b)))) + C * w)) +
      CG * (4 * (2 * R + 1) ^ 4 * C * r + 1 + (C + 1)) ^ 4 * Real.exp (-(ν * R)) := by
  obtain ⟨CG, hCG, hG⟩ := hGC
  refine ⟨CG, hCG, ?_⟩
  intro p hb Lc Lf hLf R hR c C η ν' w hc Kt Km hIt hVI hV hKm hIm hw hW hS ν hν P hP B hB0 r hr hB
  have hC : 0 ≤ C := C_nonneg_of_bound hIt.2.2.2.1
  have hSp := Lib.Misc.Sp_nonneg c
  set nB : ℝ := 4 * (2 * R + 1) ^ 4 with hnB
  have hnB0 : 0 ≤ nB := by positivity
  set rμ : ℝ := nB * C * r + 1 with hrμ
  set C0 : ℝ := C + 1 with hC0
  set E : ℝ := C * Lib.Misc.Sp c * Real.exp (-(c * ((Lc : ℕ) - 1 - (2 * p.b * R + 2 * p.b)))) + C * w
    with hE
  have hE0 : 0 ≤ E := by positivity
  set δ : ℝ := (nB * r + 1) * E with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hrμ1 : 1 ≤ rμ := by have : 0 ≤ nB * C * r := by positivity
                           linarith
  have hC01 : 1 ≤ C0 := by linarith
  set X := Lib.Misc.Xset p.b R
  set μ := meanX (Lib.Misc.HatLink p.b R) (JLT p Lc Lf Kt B)
  set Γ := covX (N := N) (Lib.Misc.HatLink p.b R) (gammaT p Lc Lf Kt)
  set μJ := (Km.jmap p).act (Lib.Misc.boxField R B)
  set ΓJ := scalarCov (N := N) (Km.gamma p)
  set μ' := meanZ p.b R μJ
  set Γ' := covZ (N := N) p.b R ΓJ
  have hBz0 : ∀ g, ¬ InBox R g → Lib.Misc.boxField R B g = 0 := fun g hg => Lib.Misc.boxField_of_not B hg
  have hBz : ∀ g, ‖Lib.Misc.boxField R B g‖ ≤ r := norm_boxField_le hr hB
  have hpsdΓ : ∀ l (es : Fin l → Link ℤ), (covMatGen Γ es).PosSemidef :=
    fun l es => ((isCentred_yField (Lib.Misc.HatLink p.b R) hS).2 l es).1
  have hpsdJ : ∀ l (es : Fin l → Link ℤ), (covMatGen ΓJ es).PosSemidef :=
    fun l es => covMatGen_scalarCov_psd hIm.2.1 es
  have hpsdΓ' : ∀ l (es : Fin l → Link ℤ), (covMatGen Γ' es).PosSemidef :=
    fun l es => covMatGen_restrict_psd ΓJ (Lib.Misc.HatLink p.b R) es (hpsdJ l es)
  have hμJ : ∀ e, ‖μJ e‖ ≤ rμ := fun e =>
    (norm_act_le hIm hc hC hBz0 hr hBz e).trans (by linarith)
  have hμbd : ∀ e, ‖μ e‖ ≤ rμ ∧ ‖μ' e‖ ≤ rμ := fun e =>
    ⟨(norm_meanX_le hVI hc hLf hC hR hB0 hr hB e).trans (by linarith), by
      show ‖meanZ p.b R μJ e‖ ≤ rμ
      unfold meanZ
      split_ifs
      · exact hμJ e
      · rw [norm_zero]; linarith⟩
  have hΓJ : ∀ q q', |ΓJ q q'| ≤ C0 := fun q q' =>
    (abs_scalarCov_le hIm hc hC q q').trans (by linarith)
  have hΓbd : ∀ q q', |Γ q q'| ≤ C0 ∧ |Γ' q q'| ≤ C0 := fun q q' =>
    ⟨(abs_covX_le hVI hc hLf hC q q').trans (by linarith),
      (abs_covZ_le hIm hc hC q q').trans (by linarith)⟩
  have hδμ : ∀ e, ‖μ e - μ' e‖ ≤ δ * Real.exp (0 * (pdist e.1 0 : ℝ)) := fun e => by
    rw [zero_mul, Real.exp_zero, mul_one]
    refine (norm_mean_sub_le hc hb hLf hIt hVI hV hKm hw hW hR hB0 hr hB e).trans ?_
    rw [hδ]
    have : nB * E * r ≤ nB * r * E := by ring_nf; exact le_rfl
    nlinarith
  have hδΓ : ∀ q q', |Γ q q' - Γ' q q'| ≤
      δ * Real.exp (0 * ((pdist q.1.1 0 : ℝ) + (pdist q'.1.1 0 : ℝ))) := fun q q' => by
    rw [zero_mul, Real.exp_zero, mul_one]
    refine (abs_cov_sub_le hc hb hLf hIt hVI hV hKm hw hW q q').trans ?_
    rw [hδ]
    have : 0 ≤ nB * r * E := by positivity
    nlinarith
  have hzμ : ∀ e, ‖μJ e - μJ e‖ ≤ 0 * Real.exp (0 * (pdist e.1 0 : ℝ)) := fun e => by simp
  have hzΓ : ∀ q q', |ΓJ q q' - ΓJ q q'| ≤
      0 * Real.exp (0 * ((pdist q.1.1 0 : ℝ) + (pdist q'.1.1 0 : ℝ))) := fun q q' => by simp
  have hwn : ∀ Q : Poly N 4, Q.wnorm ν ≤ 1 → Q.wnorm ν ≠ ⊤ :=
    fun Q hQ => ne_top_of_le_ne_top ENNReal.one_ne_top hQ
  have hPX : (PX P X).wnorm ν ≤ 1 := (wnorm_polyRestr_le P _ _ ν).trans hP
  have G1 := hG 4 (by norm_num) le_rfl rμ C0 δ 0 ν hrμ1 hC01 hδ0 le_rfl (by linarith) μ μ' Γ Γ'
    (fun l es => ⟨hpsdΓ l es, hpsdΓ' l es⟩) hμbd hΓbd hδμ hδΓ (PX P X) (hwn _ hPX)
  have GJ := fun (Q : Poly N 4) (hQ : Q.wnorm ν ≤ 1) => hG 4 (by norm_num) le_rfl rμ C0 0 0 ν hrμ1
    hC01 le_rfl le_rfl (by linarith) μJ μJ ΓJ ΓJ (fun l es => ⟨hpsdJ l es, hpsdJ l es⟩)
    (fun e => ⟨hμJ e, hμJ e⟩) (fun q q' => ⟨hΓJ q q', hΓJ q q'⟩) hzμ hzΓ Q (hwn _ hQ)
  have G2 := GJ (PX P X) hPX
  have G3 := GJ (PnX P X) ((wnorm_polyRestr_le P _ _ ν).trans hP)
  have G4 := GJ (PnX P (Hset p.b R)) ((wnorm_polyRestr_le P _ _ ν).trans hP)
  have hZ := integral_PX_eq hS P (JLT p Lc Lf Kt B) G1.2.2.2.2.1
  have hcongr : gaussPolyExpGen (PX P X) μ' Γ' = gaussPolyExpGen (PX P X) μJ ΓJ := by
    refine gaussPolyExpGen_PX_congr P X (fun e he => ?_) (fun q q' hq hq' => ?_)
    · show meanZ p.b R μJ e = μJ e
      simp [meanZ, he.1]
    · show covZ p.b R ΓJ q q' = ΓJ q q'
      simp [covZ, hq.1, hq'.1]
  have hsplit := gaussPolyExpGen_split P X G2.1 G3.1
  have hPnX : gaussPolyExpGen (PnX P X) μJ ΓJ = gaussPolyExpGen (PnX P (Hset p.b R)) μJ ΓJ := by
    refine gaussPolyExpGen_PnX_eq P (T := {e | inTree p.b e}) (fun e he => he.1)
      (fun e he hX => by
        by_contra hT
        exact hX ⟨he, hT⟩) fun l es i hi F => ?_
    refine gaussTermGen_vanish es (hpsdJ l es) i (act_jmap_tree p Km _ hi) (fun a => ?_) F
    show (if a = a then Km.gamma p (es i) (es i) else 0) = 0
    rw [if_pos rfl, gamma_tree_diag p Km hi]
  have hb0 : 0 < p.b := hb
  have hfar : |gaussPolyExpGen (PnX P (Hset p.b R)) μJ ΓJ| ≤
      CG * (rμ + C0) ^ 4 * Real.exp (-(ν * R)) := by
    refine G4.2.2.1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (wnorm_PnX_hat_le hb0 hν.le P hP)
  have hdiff : |gaussPolyExpGen (PX P X) μ Γ - gaussPolyExpGen (PX P X) μ' Γ'| ≤
      CG * (rμ + C0) ^ 3 * δ := by
    refine G1.2.2.2.1.trans ?_
    have h1 : ((PX P X).wnorm ν).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hPX)
    have : (0 : ℝ) ≤ CG * (rμ + C0) ^ (4 - 1) * δ := by positivity
    calc CG * (rμ + C0) ^ (4 - 1) * δ * ((PX P X).wnorm ν).toReal
        ≤ CG * (rμ + C0) ^ (4 - 1) * δ * 1 := mul_le_mul_of_nonneg_left h1 this
      _ = CG * (rμ + C0) ^ 3 * δ := by norm_num
  rw [hZ, hsplit, hPnX, ← hcongr]
  calc |gaussPolyExpGen (PX P X) μ Γ -
        (gaussPolyExpGen (PX P X) μ' Γ' + gaussPolyExpGen (PnX P (Hset p.b R)) μJ ΓJ)|
      ≤ |gaussPolyExpGen (PX P X) μ Γ - gaussPolyExpGen (PX P X) μ' Γ'| +
          |gaussPolyExpGen (PnX P (Hset p.b R)) μJ ΓJ| := by
        rw [sub_add_eq_sub_sub]; exact abs_sub _ _
    _ ≤ _ := add_le_add hdiff hfar

end YMFlow.M1.Backstep

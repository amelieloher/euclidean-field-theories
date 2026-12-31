module

public import YMFlow.M3.Proofs.Annulus.Piece
public import YMFlow.M3.Proofs.Annulus.Weights
public import YMFlow.M3.Proofs.Annulus.Tail
public import YMFlow.Lib.Poly.Poly03
public import YMFlow.Lib.Ward.Ward08
public import YMFlow.Lib.Ward.Ward12
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Taylor.Taylor06

/-!
# l.annulus, helper: polynomial bounds of the lattice lines of a piece

`|φ_b| ≤ 8(|x| + |U| + |U'|)²`, `n₃(phT) ≤ 3(1+|φ_b|)²c_A`, the midpoints of the slots in terms of the sizes of
the shapes, and `|lineP| ≤ K_ψ K Q^{3(m+4)}` with `Q = 1 + |x| + d + d'` for lines of polynomial growth
(`lineP_le`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow.Lib.Ward

variable {N : ℕ}

lemma abs_dot4_le (u v : Dir → ℝ) {B : ℝ} (hv : ∀ i, |v i| ≤ B) : |LineFrame.dot4 u v| ≤ 4 * ‖u‖ * B := by
  unfold LineFrame.dot4
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hB : 0 ≤ B := (abs_nonneg _).trans (hv 0)
  calc ∑ i, |u i * v i| ≤ ∑ _i : Dir, ‖u‖ * B := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm u i) (hv i) (abs_nonneg _) (norm_nonneg _)
    _ = 4 * ‖u‖ * B := by simp; ring

lemma abs_perpV_le (x : Dir → ℝ) (i : Dir) : |perpV x i| ≤ 4 * ‖x‖ := by
  unfold perpV Matrix.mulVec dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |OmegaM i j * x j| ≤ ∑ _j : Dir, ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        have h1 : |OmegaM i j| ≤ 1 := by unfold OmegaM; split_ifs <;> simp
        have h2 : |x j| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x j
        nlinarith [abs_nonneg (OmegaM i j), abs_nonneg (x j)]
    _ = 4 * ‖x‖ := by simp

lemma abs_phase_le (x u u' : Dir → ℝ) : |phase x u u'| ≤ 8 * (‖x‖ + ‖u‖ + ‖u'‖) ^ 2 := by
  unfold phase
  have h1 := abs_dot4_le u (perpV x) (abs_perpV_le x)
  have h2 := abs_dot4_le u' (perpV (x + u)) (abs_perpV_le (x + u))
  have h3 : ‖x + u‖ ≤ ‖x‖ + ‖u‖ := norm_add_le x u
  have hx := norm_nonneg x; have hu := norm_nonneg u; have hu' := norm_nonneg u'
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h4 := abs_add_le (LineFrame.dot4 u (perpV x)) (LineFrame.dot4 u' (perpV (x + u)))
  have h5 : 4 * ‖u'‖ * (4 * ‖x + u‖) ≤ 4 * ‖u'‖ * (4 * (‖x‖ + ‖u‖)) := by gcongr
  nlinarith [mul_nonneg hx hu, mul_nonneg hx hu', mul_nonneg hu hu']

lemma abs_phaseF_le (b : Fin 3) (p : Sp3) : |phaseF b p| ≤ 8 * (‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖) ^ 2 := by
  refine (abs_phase_le _ _ _).trans ?_
  have h1 : ‖p.2.1 b‖ ≤ ‖p.2.1‖ := norm_le_pi_norm _ b
  have h2 : ‖p.2.2 b‖ ≤ ‖p.2.2‖ := norm_le_pi_norm _ b
  gcongr

lemma phT_eq (X : Lie N) (b : Fin 3) (q γ : LieIdx N) (p : Sp3) :
    phT X b q γ p = tT fun t => YMFlow.Lib.SUChart.ex (adMat X) (phaseF b p * t) q γ := by
  refine T3.ext fun n => ?_
  rw [tT_apply, YMFlow.Lib.Taylor.taylorCoeff_ex_entry]
  simp only [phT, T3.mk_apply]
  ring

lemma n3_phT_le (X : Lie N) (b : Fin 3) (q γ : LieIdx N) (p : Sp3) :
    n3 (phT X b q γ p) ≤ 3 * (1 + |phaseF b p|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) := by
  rw [phT_eq]; exact n3_tT_ex _ _ _ _

lemma abs_apply_le_n3 (a : T3) (n : Fin 3) : |a n| ≤ n3 a := by
  unfold n3
  have := abs_nonneg (a 0); have := abs_nonneg (a 1); have := abs_nonneg (a 2)
  fin_cases n <;> simp <;> linarith

lemma n3_prod3_le (f : Fin 3 → T3) : n3 (∏ b, f b) ≤ ∏ b, n3 (f b) := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  refine (n3_mul_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (n3_mul_le _ _) (n3_nonneg _)

/-! ## The midpoints of the slots -/

lemma enorm4_midpt_shp0 (δ : D3) (s : Pt ℤ × Pt ℤ) : enorm4 (midpt (shp δ s 0)) ≤ 1 := by
  have e : midpt (shp δ s 0) = (1 / 2 : ℝ) • (Pi.single δ.1 1 : Dir → ℝ) := by
    have h0 : ptR (0 : Pt ℤ) = 0 := by funext i; simp [ptR]
    simp only [shp, vcfg, Matrix.cons_val_zero, midpt, h0, zero_add]
  rw [e]; exact enorm4_half δ.1

lemma enorm4_midE (w : WCfg) (b : Fin 3) :
    enorm4 (midpt (lnkE (cfgOf w) b)) ≤ 1 + 4 * vdS w.1.1 w.2.1.1 := by
  rw [lnkE_cfgOf]
  have e : midpt (shp w.1.1 w.2.1.1 b) =
      midpt (shp w.1.1 w.2.1.1 0) + (offE w.1.1 w.2.1.1 b - offE w.1.1 w.2.1.1 0) := by
    simp only [offE]; abel
  rw [e]
  have h1 := YMFlow.Lib.Taylor.enorm4_add_le (midpt (shp w.1.1 w.2.1.1 0)) (offE w.1.1 w.2.1.1 b - offE w.1.1 w.2.1.1 0)
  have h2 := Lib.Poly.enorm4_le (offE w.1.1 w.2.1.1 b - offE w.1.1 w.2.1.1 0)
  have h3 := norm_sub_le (offE w.1.1 w.2.1.1 b) (offE w.1.1 w.2.1.1 0)
  have h4 : ‖offE w.1.1 w.2.1.1 b‖ ≤ vdS w.1.1 w.2.1.1 := (norm_le_pi_norm _ b).trans (norm_offE_le _ _)
  have h5 : ‖offE w.1.1 w.2.1.1 0‖ ≤ vdS w.1.1 w.2.1.1 := (norm_le_pi_norm _ 0).trans (norm_offE_le _ _)
  have h6 := enorm4_midpt_shp0 w.1.1 w.2.1.1
  linarith

/-- `Q = 1 + |x| + d + d'`. -/
def Qw (w : WCfg) : ℝ := 1 + ‖(pOf w).1‖ + vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2

lemma one_le_Qw (w : WCfg) : 1 ≤ Qw w := by
  have := vdS_nonneg w.1.1 w.2.1.1; have := vdS_nonneg w.1.2 w.2.1.2; have := norm_nonneg (pOf w).1
  unfold Qw; linarith

lemma norm_U_le (w : WCfg) : ‖(pOf w).2.1‖ ≤ vdS w.1.1 w.2.1.1 := norm_offE_le _ _

lemma norm_U'_le (w : WCfg) : ‖(pOf w).2.2‖ ≤ vdS w.1.2 w.2.1.2 := norm_offE_le _ _

lemma enorm4_midF (w : WCfg) (b : Fin 3) :
    enorm4 (midpt (lnkF (cfgOf w) b)) ≤ 1 + 6 * vdS w.1.1 w.2.1.1 + 2 * ‖(pOf w).1‖ + 2 * vdS w.1.2 w.2.1.2 := by
  have e : midpt (lnkF (cfgOf w) b) = midpt (lnkE (cfgOf w) b) - ((pOf w).1 + (pOf w).2.1 b - (pOf w).2.2 b) := by
    rw [← disp_eq]; abel
  rw [e]
  have h1 := enorm4_sub_le (midpt (lnkE (cfgOf w) b)) ((pOf w).1 + (pOf w).2.1 b - (pOf w).2.2 b)
  have h2 := Lib.Poly.enorm4_le ((pOf w).1 + (pOf w).2.1 b - (pOf w).2.2 b)
  have h3 : ‖(pOf w).1 + (pOf w).2.1 b - (pOf w).2.2 b‖ ≤ ‖(pOf w).1‖ + ‖(pOf w).2.1 b‖ + ‖(pOf w).2.2 b‖ :=
    (norm_sub_le _ _).trans (by linarith [norm_add_le (pOf w).1 ((pOf w).2.1 b)])
  have h4 : ‖(pOf w).2.1 b‖ ≤ vdS w.1.1 w.2.1.1 := (norm_le_pi_norm _ b).trans (norm_U_le w)
  have h5 : ‖(pOf w).2.2 b‖ ≤ vdS w.1.2 w.2.1.2 := (norm_le_pi_norm _ b).trans (norm_U'_le w)
  have h6 := enorm4_midE w b
  linarith

lemma frame_arg_le (w : WCfg) (b : Fin 3) :
    1 + ‖(pOf w).1‖ + enorm4 (midpt (lnkE (cfgOf w) b)) + enorm4 (midpt (lnkF (cfgOf w) b)) ≤ 10 * Qw w := by
  have h1 := enorm4_midE w b; have h2 := enorm4_midF w b
  have := vdS_nonneg w.1.1 w.2.1.1; have := vdS_nonneg w.1.2 w.2.1.2; have := norm_nonneg (pOf w).1
  unfold Qw; linarith

lemma phase_arg_le (w : WCfg) (b : Fin 3) : 1 + |phaseF b (pOf w)| ≤ 9 * Qw w ^ 2 := by
  have h1 := abs_phaseF_le b (pOf w)
  have h2 : ‖(pOf w).1‖ + ‖(pOf w).2.1‖ + ‖(pOf w).2.2‖ ≤ Qw w := by
    have := norm_U_le w; have := norm_U'_le w; unfold Qw; linarith
  have h0 : 0 ≤ ‖(pOf w).1‖ + ‖(pOf w).2.1‖ + ‖(pOf w).2.2‖ := by positivity
  have hQ := one_le_Qw w
  have h3 := pow_le_pow_left₀ h0 h2 2
  nlinarith

/-- **Polynomial growth of a family of lines** (in the separation and the positions). -/
def LineGrowth (X : Lie N) (G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)) (Kg : ℝ) (m : ℕ) : Prop :=
  ∀ (x : Dir → ℝ) (b : Fin 3) (e f : Link ℤ) (γ β : LieIdx N),
    n3 (tT fun t => (G x b).frame X linkSites linkSites t e f γ β) ≤
      Kg * (1 + ‖x‖ + enorm4 (midpt e) + enorm4 (midpt f)) ^ m

/-- **The lines of a piece grow polynomially.** -/
theorem lineP_le {X : Lie N} {ψ : (Dir → ℝ) → ℝ} {Kψ : ℝ} (hψ : ∀ x, |ψ x| ≤ Kψ)
    {G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)} {Kg : ℝ} {m : ℕ} (hKg : 0 ≤ Kg) (hG : LineGrowth X G Kg m)
    (q r : Fin 3 → LieIdx N) (n : Fin 3) (w : WCfg) :
    |lineP X ψ G q r n w| ≤
      Kψ * (Fintype.card (LieIdx N) * (243 * YMFlow.Lib.Taylor.cA (adMat X) * Kg * 10 ^ m)) ^ 3 *
        Qw w ^ (3 * (m + 4)) := by
  have hcA := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  have hQ := one_le_Qw w
  have hQ0 : 0 ≤ Qw w := by linarith
  set B : ℝ := Fintype.card (LieIdx N) * (243 * YMFlow.Lib.Taylor.cA (adMat X) * Kg * 10 ^ m) * Qw w ^ (m + 4)
  have hb : ∀ b, n3 (∑ γ, phT X b (q b) γ (pOf w) * tT (fun t => (G (sepL (cfgOf w)) b).frame X linkSites linkSites t
      (lnkE (cfgOf w) b) (lnkF (cfgOf w) b) γ (r b))) ≤ B := by
    intro b
    refine (n3_sum_le _ _).trans ?_
    have hterm : ∀ γ, n3 (phT X b (q b) γ (pOf w) * tT (fun t => (G (sepL (cfgOf w)) b).frame X linkSites linkSites t
        (lnkE (cfgOf w) b) (lnkF (cfgOf w) b) γ (r b))) ≤
        243 * YMFlow.Lib.Taylor.cA (adMat X) * Kg * 10 ^ m * Qw w ^ (m + 4) := by
      intro γ
      refine (n3_mul_le _ _).trans ?_
      have h1 := n3_phT_le X b (q b) γ (pOf w)
      have h1' : (1 + |phaseF b (pOf w)|) ^ 2 ≤ (9 * Qw w ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (phase_arg_le w b) 2
      have h2 := hG (sepL (cfgOf w)) b (lnkE (cfgOf w) b) (lnkF (cfgOf w) b) γ (r b)
      have h2' : (1 + ‖sepL (cfgOf w)‖ + enorm4 (midpt (lnkE (cfgOf w) b)) + enorm4 (midpt (lnkF (cfgOf w) b))) ^ m ≤
          (10 * Qw w) ^ m :=
        pow_le_pow_left₀ (by linarith [YMFlow.Lib.Misc.enorm4_nonneg (midpt (lnkE (cfgOf w) b)),
          YMFlow.Lib.Misc.enorm4_nonneg (midpt (lnkF (cfgOf w) b)), norm_nonneg (pOf w).1])
          (frame_arg_le w b) m
      calc n3 (phT X b (q b) γ (pOf w)) * n3 (tT (fun t => (G (sepL (cfgOf w)) b).frame X linkSites linkSites t
            (lnkE (cfgOf w) b) (lnkF (cfgOf w) b) γ (r b)))
          ≤ (3 * (9 * Qw w ^ 2) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X)) * (Kg * (10 * Qw w) ^ m) := by
            refine mul_le_mul (h1.trans ?_) (h2.trans ?_) (n3_nonneg _) (by positivity)
            · gcongr
            · exact mul_le_mul_of_nonneg_left h2' hKg
        _ = 243 * YMFlow.Lib.Taylor.cA (adMat X) * Kg * 10 ^ m * Qw w ^ (m + 4) := by ring
    calc ∑ γ, n3 (phT X b (q b) γ (pOf w) * tT (fun t => (G (sepL (cfgOf w)) b).frame X linkSites linkSites t
          (lnkE (cfgOf w) b) (lnkF (cfgOf w) b) γ (r b)))
        ≤ ∑ _γ : LieIdx N, 243 * YMFlow.Lib.Taylor.cA (adMat X) * Kg * 10 ^ m * Qw w ^ (m + 4) :=
          Finset.sum_le_sum fun γ _ => hterm γ
      _ = B := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, B]; ring
  have hB : 0 ≤ B := by positivity
  have hH : n3 (lineH X (G (sepL (cfgOf w))) (lnkE (cfgOf w)) (lnkF (cfgOf w)) q r) ≤ B ^ 3 := by
    rw [lineH_eq]
    refine (n3_prod3_le _).trans ?_
    rw [Fin.prod_univ_three]
    have e : B ^ 3 = B * B * B := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul (hb 0) (hb 1) (n3_nonneg _) hB) (hb 2) (n3_nonneg _) (by positivity)
  unfold lineP
  rw [abs_mul]
  have hK : 0 ≤ Kψ := (abs_nonneg _).trans (hψ 0)
  calc |ψ (sepL (cfgOf w))| * |lineH X (G (sepL (cfgOf w))) (lnkE (cfgOf w)) (lnkF (cfgOf w)) q r n|
      ≤ Kψ * B ^ 3 := mul_le_mul (hψ _) ((abs_apply_le_n3 _ n).trans hH) (abs_nonneg _) hK
    _ = _ := by simp only [B]; ring

end YMFlow.M3.Proofs.Annulus

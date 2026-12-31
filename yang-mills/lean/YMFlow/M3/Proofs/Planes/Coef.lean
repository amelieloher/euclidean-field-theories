module

public import YMFlow.M3.Statements.Slope
public import YMFlow.Lib.Taylor.XT1
public import YMFlow.Lib.Ward.RL1

/-!
# l.planes, helper: the coefficients of the varied lines

`F^{[n]} = Σ_{a+b=n} [t^a]Υ(x,y)·[t^b]frame F` (`coef_frame`, since `eval F = Υ(x,y)·frame F`). With l.polygen,
`[t^j]frame(𝒟ℳ̇ + ℳ̇*𝒟*) = -[t^j]polygenRHS`, and `Gdot - polygenRHS = t²·P(x)·ad_X²` (`Gdot_sub_polygenRHS`), so the
kernel `𝒢̇ + 𝒟ℳ̇ + ℳ̇*𝒟*` has the coefficients `0, 0, P(m_e - m_{e'}) ad_X²` (`K_coef`). The kernel `𝒮̇` has the
coefficients `0, 0, 𝔮(x-x')/(192π²) ad_X²`, and `𝒩̇ = 𝒮̇𝒟*` the coefficients `0, 0,
(𝔮(x - tgt e) - 𝔮(x - x_e))/(192π²) ad_X²` (`Ndot_coef`).
-/

@[expose] public section

noncomputable section

open Matrix Filter Topology

namespace YMFlow.M3.Proofs.Planes

open YMFlow

variable {N : ℕ}

/-! ## Polynomials in `t` and transports -/

theorem cd_pow (m : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n fun t : ℝ => t ^ m := contDiff_id.pow m

theorem cdAt_pow (m j : ℕ) : ContDiffAt ℝ j (fun t : ℝ => t ^ m) 0 := (cd_pow m).contDiffAt

theorem smoothM_Upsilon (X : Lie N) (x y : Dir → ℝ) : Lib.Taylor.SmoothM fun t => Upsilon X t x y := by
  simp only [Lib.SUChart.Upsilon_eq_Ex]
  exact Lib.Taylor.smoothM_Ex X _

theorem tcM_zero_Upsilon (X : Lie N) (x y : Dir → ℝ) : Lib.Taylor.tcM 0 (fun t => Upsilon X t x y) = 1 := by
  ext α β
  simp only [Lib.Taylor.tcM, Lib.Taylor.taylorCoeff_zero_eq]
  rw [Lib.SUChart.Upsilon_eq_Ex, mul_zero, Lib.SUChart.Ex_zero]

/-- **The coefficients of a kernel from its value in transport frames.** -/
theorem coef_frame {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') (s : S)
    (s' : S') (n : Fin 3) :
    F n s s' = ∑ a ∈ Finset.range ((n : ℕ) + 1), Lib.Taylor.tcM a (fun t => Upsilon X t (dS.pos s) (dS'.pos s')) *
      Lib.Taylor.tcM ((n : ℕ) - a) (fun t => F.frame X dS dS' t s s') := by
  rw [← Lib.Taylor.tcM_eval F s s' n, ← Lib.Taylor.tcM_mul (smoothM_Upsilon X _ _) (Lib.Taylor.smoothM_frame X dS dS' F s s') (by omega)]
  congr 1
  funext t
  rw [TKer.frame, ← Matrix.mul_assoc, Lib.Misc.Upsilon_mul_symm, Matrix.one_mul]

theorem tcM_t2 (c : ℝ) (A : LieEnd N) (j : ℕ) :
    Lib.Taylor.tcM j (fun t => (t ^ 2 * c) • A) = if j = 2 then c • A else 0 := by
  ext α β
  simp only [Lib.Taylor.tcM, Matrix.smul_apply, smul_eq_mul]
  rw [show (fun t : ℝ => t ^ 2 * c * A α β) = fun t => (c * A α β) * t ^ 2 by funext t; ring,
    Lib.Misc.tc_const_mul _ (cdAt_pow 2 j), Lib.Misc.tc_pow_id]
  split_ifs <;> simp

theorem smoothM_t2 (c : ℝ) (A : LieEnd N) : Lib.Taylor.SmoothM fun t => (t ^ 2 * c) • A :=
  Lib.Taylor.SmoothM.smul ((cd_pow 2).mul contDiff_const) (Lib.Taylor.SmoothM.const _)

theorem smoothM_t12 (a b : ℝ) (A B : LieEnd N) : Lib.Taylor.SmoothM fun t => (t * a) • A + (t ^ 2 * b) • B := by
  have hg : ContDiff ℝ 2 fun t : ℝ => t * a := contDiff_id.mul contDiff_const
  exact (Lib.Taylor.SmoothM.smul hg (Lib.Taylor.SmoothM.const A)).add (smoothM_t2 b B)

/-- `Σ_{a≤n} [t^a]Υ·[t^{n-a}](t²cA) = [n = 2] cA`. -/
theorem sum_Ups_t2 (X : Lie N) (x y : Dir → ℝ) (c : ℝ) (A : LieEnd N) (n : Fin 3) :
    ∑ a ∈ Finset.range ((n : ℕ) + 1), Lib.Taylor.tcM a (fun t => Upsilon X t x y) * Lib.Taylor.tcM ((n : ℕ) - a)
      (fun t => (t ^ 2 * c) • A) = if (n : ℕ) = 2 then c • A else 0 := by
  simp only [tcM_t2]
  fin_cases n
  · simp
  · simp [Finset.sum_range_succ]
  · simp [Finset.sum_range_succ, tcM_zero_Upsilon]

/-! ## `𝒢̇ + 𝒟ℳ̇ + ℳ̇*𝒟*` -/

/-- The polynomial of the proof of l.planes (B:814): `(4π²)⁻¹(𝔮/48 I - |x|²/4 Ω² - ½x^⊥(x^⊥)ᵀ - (|x|²I+2xxᵀ)/24)`. -/
def Pq (i j : Dir) (x : Dir → ℝ) : ℝ :=
  1 / (4 * Real.pi ^ 2) * (((if i = j then qfrak x / 48 else 0) - esq x / 4 * (OmegaM * OmegaM) i j) -
    ((1 / 2 : ℝ) * perpV x i * perpV x j + ((if i = j then esq x else 0) + 2 * x i * x j) / 24))

theorem Gdot_sub_polygenRHS (X : Lie N) (t : ℝ) (i j : Dir) (x : Dir → ℝ) :
    Gdot X t i j x - M3.polygenRHS X t i j x = (t ^ 2 * Pq i j x) • (adMat X * adMat X) := by
  unfold Gdot M3.polygenRHS Pq zfrak
  rw [smul_mul_smul_comm]
  module

theorem Gdot_eq (X : Lie N) (t : ℝ) (i j : Dir) (x : Dir → ℝ) :
    Gdot X t i j x = (t * (1 / (4 * Real.pi ^ 2) * OmegaM i j)) • adMat X +
      (t ^ 2 * (1 / (4 * Real.pi ^ 2) * ((if i = j then qfrak x / 48 else 0) - esq x / 4 * (OmegaM * OmegaM) i j))) •
        (adMat X * adMat X) := by
  unfold Gdot zfrak
  rw [smul_mul_smul_comm]
  module

theorem smoothM_Gdot (X : Lie N) (i j : Dir) (x : Dir → ℝ) : Lib.Taylor.SmoothM fun t => Gdot X t i j x := by
  simp only [Gdot_eq]
  exact smoothM_t12 _ _ _ _

theorem smoothM_polygenRHS (X : Lie N) (i j : Dir) (x : Dir → ℝ) :
    Lib.Taylor.SmoothM fun t => M3.polygenRHS X t i j x := by
  have h : ∀ t, M3.polygenRHS X t i j x = (t * (1 / (4 * Real.pi ^ 2) * OmegaM i j)) • adMat X +
      (t ^ 2 * (1 / (4 * Real.pi ^ 2) * ((if i = j then qfrak x / 48 else 0) - esq x / 4 * (OmegaM * OmegaM) i j) -
        Pq i j x)) • (adMat X * adMat X) := by
    intro t
    have h1 := Gdot_sub_polygenRHS X t i j x
    rw [Gdot_eq] at h1
    have h2 : M3.polygenRHS X t i j x = (t * (1 / (4 * Real.pi ^ 2) * OmegaM i j)) • adMat X +
        (t ^ 2 * (1 / (4 * Real.pi ^ 2) * ((if i = j then qfrak x / 48 else 0) -
          esq x / 4 * (OmegaM * OmegaM) i j))) • (adMat X * adMat X) - (t ^ 2 * Pq i j x) • (adMat X * adMat X) := by
      rw [← h1]; abel
    rw [h2]
    module
  simp only [h]
  exact smoothM_t12 _ _ _ _

/-- **`(𝒢̇ + 𝒟ℳ̇ + ℳ̇*𝒟*)^{[n]}(e,e') = [n = 2] P(m_e - m_{e'}) ad_X²`**, from l.polygen. -/
theorem K_coef (X : Lie N)
    (hP : ∀ (j : Fin 3) (e e' : Link ℤ) (α β : LieIdx N),
      taylorCoeff j (fun t => (-((Dker0 X).mul (MdotKer X)) - (MdotKer X).adj.mul (Dker0 X).adj).frame X
          linkSites linkSites t e e' α β) =
        taylorCoeff j (fun t => M3.polygenRHS X t e.2 e'.2 (midpt e - midpt e') α β))
    (n : Fin 3) (e e' : Link ℤ) :
    (M3.GdotKer X + (Dker0 X).mul (MdotKer X) + (MdotKer X).adj.mul (Dker0 X).adj) n e e' =
      if (n : ℕ) = 2 then Pq e.2 e'.2 (midpt e - midpt e') • (adMat X * adMat X) else 0 := by
  set B : TKer N (Link ℤ) (Link ℤ) := (Dker0 X).mul (MdotKer X) + (MdotKer X).adj.mul (Dker0 X).adj
  have hB : ∀ j : ℕ, j ≤ 2 → Lib.Taylor.tcM j (fun t => B.frame X linkSites linkSites t e e') =
      -Lib.Taylor.tcM j (fun t => M3.polygenRHS X t e.2 e'.2 (midpt e - midpt e')) := by
    intro j hj
    ext α β
    have h := hP ⟨j, by omega⟩ e e' α β
    have hf : (fun t => (-((Dker0 X).mul (MdotKer X)) - (MdotKer X).adj.mul (Dker0 X).adj).frame X
        linkSites linkSites t e e' α β) = fun t => -(B.frame X linkSites linkSites t e e' α β) := by
      funext t
      simp only [TKer.frame, TKer.eval, B, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_add, smul_sub, smul_neg,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Matrix.mul_add, Matrix.mul_sub,
        Matrix.mul_neg, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
      ring
    rw [hf, Lib.Misc.tc_neg ((Lib.Taylor.smoothM_frame X linkSites linkSites B e e').at hj α β)] at h
    simp only [Lib.Taylor.tcM, Matrix.neg_apply]
    linarith
  have hG : M3.GdotKer X n e e' = Lib.Taylor.tcM n fun t => Upsilon X t (midpt e) (midpt e') * Gdot X t e.2 e'.2
      (midpt e - midpt e') := by
    ext α β; rfl
  have e1 : (M3.GdotKer X + B) n e e' = M3.GdotKer X n e e' + B n e e' := rfl
  rw [show M3.GdotKer X + (Dker0 X).mul (MdotKer X) + (MdotKer X).adj.mul (Dker0 X).adj = M3.GdotKer X + B by
    simp only [B, add_assoc], e1, hG, coef_frame X linkSites linkSites B e e' n,
    Lib.Taylor.tcM_mul (smoothM_Upsilon X _ _) (smoothM_Gdot X _ _ _) (by omega), ← Finset.sum_add_distrib,
    ← sum_Ups_t2 X (midpt e) (midpt e') (Pq e.2 e'.2 (midpt e - midpt e')) (adMat X * adMat X) n]
  have hpos : ∀ f : Link ℤ, linkSites.pos f = midpt f := fun _ => rfl
  simp only [hpos]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [Finset.mem_range] at ha
  have hj : (n : ℕ) - a ≤ 2 := by omega
  rw [hB _ hj, ← Matrix.mul_add, ← sub_eq_add_neg, ← Lib.Taylor.tcM_sub' (smoothM_Gdot X _ _ _) (smoothM_polygenRHS X _ _ _) hj]
  simp only [Gdot_sub_polygenRHS]

/-! ## `𝒩̇ = 𝒮̇𝒟*` -/

theorem Sdot_eq (X : Lie N) (t : ℝ) (y : Dir → ℝ) :
    Sdot X t y = (t ^ 2 * (qfrak y / (192 * Real.pi ^ 2))) • (adMat X * adMat X) := by
  unfold Sdot zfrak
  rw [smul_mul_smul_comm, smul_smul]
  ring_nf

theorem Sd_coef (X : Lie N) (n : Fin 3) (x x' : Pt ℤ) :
    TKer.ofFrame X ptSites ptSites (fun t x x' => Sdot X t (ptR x - ptR x')) n x x' =
      if (n : ℕ) = 2 then (qfrak (ptR x - ptR x') / (192 * Real.pi ^ 2)) • (adMat X * adMat X) else 0 := by
  rw [← sum_Ups_t2 X (ptR x) (ptR x'), ← Lib.Taylor.tcM_mul (smoothM_Upsilon X _ _) (smoothM_t2 _ _) (by omega)]
  ext α β
  simp only [TKer.ofFrame, Lib.Taylor.tcM, Sdot_eq]
  rfl

/-- **`𝒩̇^{[n]}(x,e) = [n = 2](𝔮(x - tgt e) - 𝔮(x - x_e))/(192π²) ad_X²`.** -/
theorem Ndot_coef (X : Lie N) (n : Fin 3) (x : Pt ℤ) (e : Link ℤ) :
    M3.NdotKer X n x e = if (n : ℕ) = 2 then ((qfrak (ptR x - ptR e.tgt) - qfrak (ptR x - ptR e.1)) /
      (192 * Real.pi ^ 2)) • (adMat X * adMat X) else 0 := by
  unfold M3.NdotKer TKer.mul
  simp only [Sd_coef]
  fin_cases n
  · simp [Fin.sum_univ_three]
  · simp only [Fin.sum_univ_three]
    simp
  · simp only [Fin.sum_univ_three, Fin.isValue]
    norm_num
    rw [tsum_eq_sum (s := {e.tgt, e.1}) fun x' hx' => ?_, Finset.sum_pair (Lib.Torus.tgt_ne e)]
    · simp only [TKer.adj, Lib.Ward.Dker0_zero, if_true, (Lib.Torus.tgt_ne e).symm, if_false, sub_eq_add_neg, Lib.Torus.tgt_ne e]
      simp only [neg_zero, add_zero, zero_add, Matrix.transpose_one, Matrix.transpose_neg, Matrix.mul_one,
        Matrix.mul_neg, smul_neg, add_div, neg_div, add_smul, neg_smul]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
      simp [TKer.adj, Lib.Ward.Dker0_zero, hx'.1, hx'.2]

end YMFlow.M3.Proofs.Planes

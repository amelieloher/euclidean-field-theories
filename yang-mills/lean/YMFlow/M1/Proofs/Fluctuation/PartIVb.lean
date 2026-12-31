module

public import YMFlow.M1.Proofs.Fluctuation.PartIV
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.OneStep.OneStep05
public import YMFlow.Lib.Resolvent.Resolvent01
import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.SUChart.SUChart03

/-!
# Statement 4.9(iv) for one kernel (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

theorem hasSum_single_mul (g : Pt ℤ → ℝ) (y : Pt ℤ) :
    HasSum (fun x => (Pi.single x (1 : ℝ) : Pt ℤ → ℝ) y * g x) (g y) := by
  convert hasSum_ite_eq y (g y) using 1
  funext x
  by_cases h : x = y
  · subst h; simp
  · simp [Ne.symm h, h]

/-- The kernel `(e', x) ↦ (∇δ_x)(e')`. -/
def gradDelta : Link ℤ → Pt ℤ → ℝ := fun e' x => grad (Pi.single x (1 : ℝ)) e'

theorem kact_gradDelta (g : Pt ℤ → ℝ) (e' : Link ℤ) : Lib.Misc.kact gradDelta g e' = grad g e' := by
  unfold Lib.Misc.kact gradDelta grad
  have h := (hasSum_single_mul g e'.tgt).sub (hasSum_single_mul g e'.1)
  rw [← h.tsum_eq]
  exact tsum_congr fun x => by ring

theorem gradDelta_abs (g : Pt ℤ → ℝ) (e' : Link ℤ) :
    Summable (fun x => |gradDelta e' x * g x|) ∧
      ∑' x, |gradDelta e' x * g x| ≤ |g e'.tgt| + |g e'.1| := by
  have hpt : ∀ x, |gradDelta e' x * g x| ≤
      (Pi.single x (1 : ℝ) : Pt ℤ → ℝ) e'.tgt * |g x| + (Pi.single x (1 : ℝ) : Pt ℤ → ℝ) e'.1 * |g x| :=
    fun x => by
      unfold gradDelta grad
      rw [abs_mul]
      have h1 : 0 ≤ (Pi.single x (1 : ℝ) : Pt ℤ → ℝ) e'.tgt := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      have h2 : 0 ≤ (Pi.single x (1 : ℝ) : Pt ℤ → ℝ) e'.1 := by
        rw [Pi.single_apply]; split_ifs <;> norm_num
      have := abs_sub ((Pi.single x (1 : ℝ) : Pt ℤ → ℝ) e'.tgt) ((Pi.single x (1 : ℝ) : Pt ℤ → ℝ) e'.1)
      rw [abs_of_nonneg h1, abs_of_nonneg h2] at this
      have := mul_le_mul_of_nonneg_right this (abs_nonneg (g x))
      linarith
  have hs := (hasSum_single_mul (fun x => |g x|) e'.tgt).add (hasSum_single_mul (fun x => |g x|) e'.1)
  have h1 := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hs.summable
  exact ⟨h1, (Summable.tsum_le_tsum hpt h1 hs.summable).trans (le_of_eq hs.tsum_eq)⟩

theorem pdist_le_of_read (p : BlockParams) (hb : 1 ≤ p.b) {f e : Link ℤ} (h : p.TbKern f e ≠ 0) :
    pdist f.1 0 ≤ pdist e.1 0 + Lib.Resolvent.RT p := by
  have h1 := Lib.LatticeSym.pdist_le_coarse hb f.1 0
  rw [Lib.LatticeSym.pdist_coarse_zero] at h1
  refine h1.trans ((pdist_triangle _ e.1 _).trans ?_)
  rw [Lib.LatticeSym.pdist_comm' (coarseZ p.b f.1) e.1, add_comm]
  exact add_le_add le_rfl (Lib.Resolvent.TbKern_ne_zero_dist p h)

namespace Setup

variable {p : BlockParams} {K : Kern} (D : Setup p K)

theorem Γ_wrow : Lib.OneStep.WRow D.Γ (D.a / 2) (2 * D.c⁻¹ * (4 * Lib.SUChart.expSum (D.a / 2))) :=
  wrow_of_decay D.ha D.Γdecay

include D in
/-- Statement 4.9(iv). -/
theorem partIV {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν) (hK : InClass η ν K) (hg : TbGrad p) :
    Fluctuation.PartIV p K := by
  intro φ hφ
  obtain ⟨Cφ, q, hφ⟩ := hφ
  have hφ' : ∀ x, |φ x| ≤ Cφ * pw q x := fun x => by
    have := hφ x; rwa [Real.norm_eq_abs] at this
  have hC : 0 ≤ Cφ := le_trans (abs_nonneg _) ((hφ' 0).trans (le_of_eq (by simp [pw, Lib.LatticeSym.pdist_self'])))
  have hb := D.hb
  set φb := Lib.Misc.bar p.b φ
  set v := grad φb
  set T := p.TbKern
  have hφb : ∀ x, |φb x| ≤ Cφ * pw q x := bar_poly hφ'
  have hv0 : ∀ e, inTree p.b e → v e = 0 := fun e he => grad_bar_tree hb φ he
  set Bv := 2 * Cφ * 2 ^ q
  have hBv : 0 ≤ Bv := by positivity
  have hvb : ∀ e, |v e| ≤ Bv * pw q e.1 := grad_poly hφb
  have hgb : ∀ f, |grad φ f| ≤ Bv * pw q f.1 := grad_poly hφ'
  have hTv : ∀ f, grad φ f = Lib.Misc.kact T v f := fun f => by
    have h1 := hg φb
    have h2 : (fun y => φb (coarseZ p.b y)) = φ := funext fun y => bar_coarse hb φ y
    rw [h2] at h1
    rw [← h1, Lib.Resolvent.Tb_eq_tsum]; rfl
  have hKw : Lib.OneStep.WRow K ν η⁻¹ := Lib.OneStep.wrow_of_wnorm (inv_pos.2 hη).le hK.wnorm_le
  have hTw := ttk_wrow p hb
  -- `Kv = 0`
  have hKv : ∀ e, Lib.Misc.kact K v e = 0 := fun e => by
    have hY : ∀ e', Lib.Misc.kact gradDelta φb e' = v e' := kact_gradDelta φb
    have hvan := Lib.Misc.vanishes_on_grad hη (inv_pos.2 hη).le hK.isSymm
      (Lib.Misc.rowB_of_wnorm hν.le (inv_pos.2 hη).le hK.wnorm_le)
      (Lib.Misc.colB_of_wnorm hν.le (inv_pos.2 hη).le hK.wnorm_le) hK.quad_bounds
    have h0 : ∀ x, kmul K gradDelta e x = 0 := fun x => by
      have := hvan (Finsupp.single x 1) e
      unfold kmul gradDelta
      rw [← this]
      refine tsum_congr fun e' => ?_
      congr 1
      simp [gradFin, Finsupp.onFinset_apply, Finsupp.single_eq_pi_single]
    have h2 : Summable fun e' => |K e e'| * ∑' x, |gradDelta e' x * φb x| := by
      have hpt : ∀ e', |K e e'| * ∑' x, |gradDelta e' x * φb x| ≤
          (Cφ * (2 ^ q + 1)) * (|K e e'| * pw q e'.1) := fun e' => by
        have h1 := (gradDelta_abs φb e').2
        have h3 : pw q e'.tgt ≤ 2 ^ q * pw q e'.1 := by
          have := pw_le_of (q := q) (pdist_unit_le e'.1 e'.2); norm_num at this; exact this
        have h4 : |φb e'.tgt| + |φb e'.1| ≤ Cφ * (2 ^ q + 1) * pw q e'.1 := by
          have := hφb e'.tgt; have := hφb e'.1
          nlinarith [mul_le_mul_of_nonneg_left h3 hC]
        calc |K e e'| * ∑' x, |gradDelta e' x * φb x| ≤ |K e e'| * (Cφ * (2 ^ q + 1) * pw q e'.1) :=
              mul_le_mul_of_nonneg_left (h1.trans h4) (abs_nonneg _)
          _ = _ := by ring
      exact Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _)
        (tsum_nonneg fun _ => abs_nonneg _)) hpt ((poly_row q hν hKw e).1.mul_left _)
    rw [show Lib.Misc.kact K v e = Lib.Misc.kact K (Lib.Misc.kact gradDelta φb) e from by
      unfold Lib.Misc.kact; exact tsum_congr fun e' => by rw [← hY e']; rfl,
      kact_comp_gen e (fun e' => (gradDelta_abs φb e').1) h2]
    unfold Lib.Misc.kact
    simp only [h0, zero_mul, tsum_zero]
  -- the chain `J∇φ = ΓT̄*T̄v = ΓMv = v`
  funext e
  have hact : (K.jmap p).act (grad φ) e = Lib.Misc.kact (K.jmap p) (grad φ) e := by
    simp only [Kern.act, smul_eq_mul, Lib.Misc.kact]
  rw [hact, D.jmap_eq]
  have hA1 : ∀ e', Summable fun f => |Lib.Misc.ktr T e' f * grad φ f| := fun e' =>
    summable_of_ne_finset_zero (s := Lib.Resolvent.colSet p e') fun f hf => by
      have : T f e' = 0 := by
        by_contra h; exact hf (Lib.Resolvent.mem_colSet p hb h)
      simp [Lib.Misc.ktr, this]
  set BT := (colCard p : ℝ) * Lib.Resolvent.Ct p * (Bv * (1 + (Lib.Resolvent.RT p : ℝ)) ^ q)
  have hTsum : ∀ e', ∑' f, |Lib.Misc.ktr T e' f * grad φ f| ≤ BT * pw q e'.1 := fun e' => by
    have hpt : ∀ f, |Lib.Misc.ktr T e' f * grad φ f| ≤
        (Bv * (1 + (Lib.Resolvent.RT p : ℝ)) ^ q * pw q e'.1) * |Lib.Misc.ktr T e' f| := fun f => by
      by_cases h : T f e' = 0
      · simp [Lib.Misc.ktr, h]
      · rw [abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ((hgb f).trans ?_) (abs_nonneg _)
        have := pw_le_of (q := q) (pdist_le_of_read p hb h)
        calc Bv * pw q f.1 ≤ Bv * ((1 + (Lib.Resolvent.RT p : ℝ)) ^ q * pw q e'.1) :=
              mul_le_mul_of_nonneg_left this hBv
          _ = _ := by ring
    have hs := ((TbKern_col p hb e').1).mul_left (Bv * (1 + (Lib.Resolvent.RT p : ℝ)) ^ q * pw q e'.1)
    refine (Summable.tsum_le_tsum hpt (hA1 e') hs).trans ?_
    rw [tsum_mul_left]
    have h2 := (TbKern_col p hb e').2
    calc Bv * (1 + (Lib.Resolvent.RT p : ℝ)) ^ q * pw q e'.1 * ∑' f, |Lib.Misc.ktr T e' f| ≤
        Bv * (1 + (Lib.Resolvent.RT p : ℝ)) ^ q * pw q e'.1 * (colCard p * Lib.Resolvent.Ct p) :=
          mul_le_mul_of_nonneg_left h2 (by have := pw_pos q e'.1; positivity)
      _ = BT * pw q e'.1 := by ring
  have hΓp := (poly_row q (half_pos D.ha) D.Γ_wrow e).1
  have hA2 : Summable fun e' => |D.Γ e e'| * ∑' f, |Lib.Misc.ktr T e' f * grad φ f| :=
    Summable.of_nonneg_of_le (fun e' => mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _))
      (fun e' => (mul_le_mul_of_nonneg_left (hTsum e') (abs_nonneg _)).trans (le_of_eq (by ring)))
      (hΓp.mul_left BT)
  rw [← kact_comp_gen e hA1 hA2]
  -- `T̄*∇φ = T̄*T̄v = Mv`
  have hKs : ∀ e', Summable fun e'' => |K e' e'' * v e''| := fun e' =>
    (poly_summable hν hKw hvb e').1
  have hts : ∀ e', Summable fun e'' => |ttk p e' e'' * v e''| := fun e' =>
    (poly_summable one_pos hTw hvb e').1
  have hB : Lib.Misc.kact (Lib.Misc.ktr T) (grad φ) = Lib.Misc.kact (Mker p K) v := by
    funext e'
    have h1 : Lib.Misc.kact (Lib.Misc.ktr T) (grad φ) e' = Lib.Misc.kact (Lib.Misc.ktr T) (Lib.Misc.kact T v) e' := by
      unfold Lib.Misc.kact; exact tsum_congr fun f => by rw [hTv]; rfl
    have hB1 : ∀ f, Summable fun e'' => |T f e'' * v e''| := fun f =>
      summable_of_ne_finset_zero (s := Lib.Resolvent.readSet p f) fun e'' he'' => by
        simp [T, Lib.Resolvent.TbKern_eq_zero p he'']
    have hB2 : Summable fun f => |Lib.Misc.ktr T e' f| * ∑' e'', |T f e'' * v e''| :=
      summable_of_ne_finset_zero (s := Lib.Resolvent.colSet p e') fun f hf => by
        have : T f e' = 0 := by
          by_contra h; exact hf (Lib.Resolvent.mem_colSet p hb h)
        simp [Lib.Misc.ktr, this]
    rw [h1, kact_comp_gen e' hB1 hB2]
    show Lib.Misc.kact (ttk p) v e' = _
    have h2 : Lib.Misc.kact (Mker p K) v e' = Lib.Misc.kact K v e' + Lib.Misc.kact (ttk p) v e' := by
      unfold Lib.Misc.kact
      rw [← Summable.tsum_add (hKs e').of_abs (hts e').of_abs]
      exact tsum_congr fun e'' => by rw [Mker_eq]; simp only [Pi.add_apply]; ring
    rw [h2, hKv, zero_add]
  rw [hB]
  -- `ΓMv = v`
  have hMs : ∀ e', Summable fun e'' => |Mker p K e' e'' * v e''| := fun e' =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e'' => by
      rw [Mker_eq]; simp only [Pi.add_apply]; rw [add_mul]; exact abs_add_le _ _)
      ((hKs e').add (hts e'))
  set BM := Bv * (η⁻¹ * Pq q ν * 1) + Bv * (Real.exp (2 * Lib.Resolvent.RT p) * SttB p * Pq q 1 * 1)
  have hMsum : ∀ e', ∑' e'', |Mker p K e' e'' * v e''| ≤ BM * pw q e'.1 := fun e' => by
    have hpt : ∀ e'', |Mker p K e' e'' * v e''| ≤ |K e' e'' * v e''| + |ttk p e' e'' * v e''| :=
      fun e'' => by rw [Mker_eq]; simp only [Pi.add_apply]; rw [add_mul]; exact abs_add_le _ _
    refine (Summable.tsum_le_tsum hpt (hMs e') ((hKs e').add (hts e'))).trans ?_
    rw [Summable.tsum_add (hKs e') (hts e')]
    have h1 := (poly_summable hν hKw hvb e').2
    have h2 := (poly_summable one_pos hTw hvb e').2
    have hp := pw_pos q e'.1
    simp only [BM]
    nlinarith
  have hD2 : Summable fun e' => |D.Γ e e'| * ∑' e'', |Mker p K e' e'' * v e''| :=
    Summable.of_nonneg_of_le (fun e' => mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _))
      (fun e' => (mul_le_mul_of_nonneg_left (hMsum e') (abs_nonneg _)).trans (le_of_eq (by ring)))
      (hΓp.mul_left BM)
  rw [kact_comp_gen e hMs hD2]
  show Lib.Misc.kact (kmul D.Γ (Mker p K)) v e = v e
  by_cases he : inTree p.b e
  · rw [hv0 e he]
    unfold Lib.Misc.kact
    refine (tsum_congr fun e'' => ?_).trans tsum_zero
    unfold kmul
    rw [(tsum_congr fun e1 => by rw [D.Γtree e e1 (Or.inl he), zero_mul]).trans tsum_zero, zero_mul]
  · unfold Lib.Misc.kact
    rw [tsum_eq_single e]
    · rw [D.ΓM_row e e he he, if_pos rfl, one_mul]
    · intro e'' he''
      by_cases ht : inTree p.b e''
      · rw [hv0 e'' ht, mul_zero]
      · rw [D.ΓM_row e e'' he ht, if_neg (Ne.symm he''), zero_mul]

end Setup

end YMFlow.M1.Fluctuation

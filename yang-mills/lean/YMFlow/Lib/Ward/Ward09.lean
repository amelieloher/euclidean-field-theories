module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.PSeries
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Ward.Ward02
public import YMFlow.Lib.Ward.Ward03
public import YMFlow.Lib.Ward.Ward04
public import YMFlow.Lib.Ward.Ward05
public import YMFlow.Lib.Ward.Ward06
public import YMFlow.Lib.Ward.Ward07
public import YMFlow.Lib.Ward.Ward08

/-!
# YMFlow.Lib.Ward.Ward09

Library subject `Ward`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.WtS`
- `YMFlow.M3.Proofs.Ward.TK3`
- `YMFlow.M3.Proofs.Ward.WOn`
- `YMFlow.M3.Proofs.Ward.Str`
- `YMFlow.M3.Proofs.Ward.Str2`
- `YMFlow.M3.Proofs.Ward.Cut`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

variable {N : ℕ}

/-- A weight on sites indexed by `ℤ⁴` and a finite type. -/
theorem isWt_of {S T : Type} [Finite T] {dS : SiteData S} (x : S → Pt ℤ) (τ : S → T)
    (hi : Function.Injective fun s => (x s, τ s)) {C : ℝ}
    (h : ∀ s, 1 + enorm4 (ptR (x s)) ≤ C * (1 + enorm4 (dS.pos s))) : IsWt (wS (N := N) dS) := by
  refine ⟨wS_one_le dS, ?_⟩
  have s1 : Summable fun q : Pt ℤ × (T × LieIdx N) => C ^ 6 * ((1 + enorm4 (ptR q.1)) ^ 6)⁻¹ := by
    have := (summable_pt.mul_left (C ^ 6))
    cases nonempty_fintype T
    rw [← (Equiv.prodComm _ _).summable_iff]
    refine (summable_prod_of_nonneg fun q => ?_).2 ⟨fun _ => this, Summable.of_finite⟩
    have := YMFlow.Lib.Misc.enorm4_nonneg (ptR q.2)
    have h6 : 0 ≤ C ^ 6 := by positivity
    exact mul_nonneg h6 (by positivity)
  have inj : Function.Injective fun p : S × LieIdx N => ((x p.1, (τ p.1, p.2)) : Pt ℤ × (T × LieIdx N)) := by
    rintro ⟨s, a⟩ ⟨s', a'⟩ hh
    simp only [Prod.mk.injEq] at hh
    have : s = s' := hi (by simp only [Prod.mk.injEq]; exact ⟨hh.1, hh.2.1⟩)
    rw [this, hh.2.2]
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (s1.comp_injective inj)
  · have := wS_one_le dS p; positivity
  · have h1 := wS_one_le dS p
    have h2 := YMFlow.Lib.Misc.enorm4_nonneg (ptR (x p.1))
    have h3 := h p.1
    have hC : 0 < C := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by unfold wS at h1; linarith : 0 ≤ 1 + enorm4 (dS.pos p.1))
      linarith
    have hx : 0 < (1 + enorm4 (ptR (x p.1))) ^ 6 := by positivity
    have hw : 0 < wS dS p ^ 6 := by positivity
    have h4 : (1 + enorm4 (ptR (x p.1))) ^ 6 ≤ C ^ 6 * wS dS p ^ 6 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h3 6
    show (wS dS p ^ 6)⁻¹ ≤ C ^ 6 * ((1 + enorm4 (ptR (x p.1))) ^ 6)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ hx, inv_mul_le_iff₀ hw, mul_comm]
    exact h4

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {N : ℕ} {S S' : Type}

/-- Sites on which `ℤ⁴` acts by translations of the positions. -/
structure SOk (dS : SiteData S) : Prop where
  neg : ∀ (u : Pt ℤ) s, dS.shift (-u) (dS.shift u s) = s
  pos : ∀ (u : Pt ℤ) s, dS.pos (dS.shift u s) = dS.pos s + ptR u

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.SOk

variable {N : ℕ} {S S' : Type}

theorem bij {dS : SiteData S} (h : SOk dS) (u : Pt ℤ) : Function.Bijective (dS.shift u) := by
  refine ⟨Function.LeftInverse.injective (h.neg u), fun s => ⟨dS.shift (-u) s, ?_⟩⟩
  have := h.neg (-u) s
  rwa [neg_neg] at this

/-- The translations act by orthogonal matrices of the class `LL`. -/
theorem ort {dS : SiteData S} (h : SOk dS) (hw : IsWt (wS (N := N) dS)) (X : Lie N) (u : Pt ℤ) :
    Ort (wS dS) (Um (dS.shift u) (Rm X dS u)) (Us (dS.shift u)) := by
  have hu := YMFlow.Lib.Misc.enorm4_nonneg (ptR u)
  have hc := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  have hA : 0 ≤ 3 * (1 + |(u 0 : ℝ)|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) := by positivity
  refine Um_ort (C := 1 + enorm4 (ptR u) + 3 * (1 + |(u 0 : ℝ)|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X)) (m := 2) (h.bij u)
    (Rm_l X dS u) hw (by linarith) (fun s a b => ?_) (fun s a b => ?_) fun s a b => ?_
  · have h1 := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos s) (ptR u)
    have h2 := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s)
    show 1 + enorm4 (dS.pos (dS.shift u s)) ≤ _ * (1 + enorm4 (dS.pos s))
    rw [h.pos]
    nlinarith [mul_nonneg hu h2, mul_nonneg hA h2]
  · have h1 := YMFlow.Lib.Taylor.enorm4_add_le (dS.pos s + ptR u) (-ptR u)
    rw [YMFlow.Lib.Taylor.enorm4_neg, add_neg_cancel_right] at h1
    have h2 := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s + ptR u)
    show 1 + enorm4 (dS.pos s) ≤ _ * (1 + enorm4 (dS.pos (dS.shift u s)))
    rw [h.pos]
    nlinarith [mul_nonneg hu h2, mul_nonneg hA h2]
  · have h2 := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s)
    refine (n3_eM_le X u (dS.pos s) b a).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end YMFlow.Lib.Ward.SOk

namespace YMFlow.Lib.Ward

variable {N : ℕ} {S S' : Type}

theorem abs_kU_le' (x y : Dir → ℝ) : 1 + |YMFlow.Lib.Misc.kU x y| ≤ ((1 + enorm4 x) * (1 + enorm4 y)) ^ 2 := by
  have a := YMFlow.Lib.Misc.abs_le_enorm4 x 0
  have b := YMFlow.Lib.Misc.abs_le_enorm4 y 0
  have c := YMFlow.Lib.Misc.abs_le_enorm4 x 1
  have d := YMFlow.Lib.Misc.abs_le_enorm4 y 1
  have hx := YMFlow.Lib.Misc.enorm4_nonneg x
  have hy := YMFlow.Lib.Misc.enorm4_nonneg y
  have h1 : |x 0 + y 0| ≤ enorm4 x + enorm4 y := (abs_add_le _ _).trans (add_le_add a b)
  have h2 : |y 1 - x 1| ≤ enorm4 x + enorm4 y := (abs_sub _ _).trans (by linarith)
  have h3 : |YMFlow.Lib.Misc.kU x y| ≤ 1 / 2 * ((enorm4 x + enorm4 y) * (enorm4 x + enorm4 y)) := by
    unfold YMFlow.Lib.Misc.kU
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (by norm_num)
  have h4 : 1 + enorm4 x + enorm4 y ≤ (1 + enorm4 x) * (1 + enorm4 y) := by nlinarith [mul_nonneg hx hy]
  have h5 := pow_le_pow_left₀ (by positivity) h4 2
  nlinarith [mul_nonneg hx hy, sq_nonneg (enorm4 x + enorm4 y)]

/-- The coefficients of the frame are those of the kernel, up to the transports. -/
theorem rapid_bound {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (h : F.RapidDecay X dS dS') (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : S × LieIdx N) (q : S' × LieIdx N),
      n3 (tl F.lab p q) * dd (dS.pos p.1) (dS'.pos q.1) ^ k ≤ C * (wS dS p * wS dS' q) ^ 4 := by
  obtain ⟨C, hC⟩ := h k
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hcA := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  refine ⟨Fintype.card (LieIdx N) * (3 * YMFlow.Lib.Taylor.cA (adMat X) * (3 * |C|)), by positivity, fun p q => ?_⟩
  obtain ⟨s, α⟩ := p
  obtain ⟨s', β⟩ := q
  set D := dd (dS.pos s) (dS'.pos s') with hD
  have hD1 : 1 ≤ D := one_le_dd _ _
  have hDk : 0 < D ^ k := by positivity
  -- the kernel from its frame
  have e1 : tl F.lab (s, α) (s', β) = ∑ γ, tT (fun t => Upsilon X t (dS.pos s) (dS'.pos s') α γ) *
      tT (fun t => F.frame X dS dS' t s s' γ β) := by
    have hU : ∀ x y : Dir → ℝ, ∀ a b, ContDiffAt ℝ 2 (fun t => Upsilon X t x y a b) 0 := fun x y a b => by
      simp only [YMFlow.Lib.SUChart.Upsilon_eq]
      exact (YMFlow.Lib.Taylor.contDiff_ex_entry _ _ a b).contDiffAt
    have hfr : ∀ γ, ContDiffAt ℝ 2 (fun t => F.frame X dS dS' t s s' γ β) 0 := fun γ => by
      unfold TKer.frame
      simp only [Matrix.mul_apply]
      exact ContDiffAt.sum fun c _ => (hU _ _ _ _).mul (contDiff_eval F s s' c β).contDiffAt
    simp only [← tT_mul (hU _ _ _ _) (hfr _)]
    rw [← tT_sum _ _ fun γ => (hU _ _ _ _).mul (hfr γ)]
    refine (tT_eval F s s' α β).symm.trans (congrArg tT (funext fun t => ?_))
    have : F.eval t s s' = Upsilon X t (dS.pos s) (dS'.pos s') * F.frame X dS dS' t s s' := by
      unfold TKer.frame
      rw [← Matrix.mul_assoc, YMFlow.Lib.Misc.Upsilon_mul_symm, Matrix.one_mul]
    rw [this, Matrix.mul_apply]
  have b1 : ∀ γ, n3 (tT fun t => F.frame X dS dS' t s s' γ β) * D ^ k ≤ 3 * |C| := fun γ => by
    have h1 : n3 (tT fun t => F.frame X dS dS' t s s' γ β) ≤ 3 * (|C| * (D ^ k)⁻¹) := by
      refine n3_le_of _ _ fun n => ?_
      rw [tT_apply]
      refine (hC n s s' γ β).trans ?_
      rw [Real.rpow_neg (by linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s - dS'.pos s')]), Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    calc _ ≤ 3 * (|C| * (D ^ k)⁻¹) * D ^ k := mul_le_mul_of_nonneg_right h1 hDk.le
      _ = _ := by field_simp
  have b2 : ∀ γ, n3 (tT fun t => Upsilon X t (dS.pos s) (dS'.pos s') α γ) ≤
      3 * YMFlow.Lib.Taylor.cA (adMat X) * (wS (N := N) dS (s, α) * wS (N := N) dS' (s', β)) ^ 4 := fun γ => by
    simp only [YMFlow.Lib.SUChart.Upsilon_eq]
    refine (n3_tT_ex _ _ _ _).trans ?_
    have h2 := pow_le_pow_left₀ (by positivity) (abs_kU_le' (dS.pos s) (dS'.pos s')) 2
    calc 3 * (1 + |YMFlow.Lib.Misc.kU (dS.pos s) (dS'.pos s')|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X)
        ≤ 3 * (((1 + enorm4 (dS.pos s)) * (1 + enorm4 (dS'.pos s'))) ^ 2) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) := by gcongr
      _ = _ := by unfold wS; ring
  have hw : 0 ≤ (wS (N := N) dS (s, α) * wS (N := N) dS' (s', β)) ^ 4 := by positivity
  rw [e1]
  calc n3 (∑ γ, tT (fun t => Upsilon X t (dS.pos s) (dS'.pos s') α γ) * tT (fun t => F.frame X dS dS' t s s' γ β)) * D ^ k
      ≤ (∑ γ : LieIdx N, 3 * YMFlow.Lib.Taylor.cA (adMat X) * (wS (N := N) dS (s, α) * wS (N := N) dS' (s', β)) ^ 4 *
          n3 (tT fun t => F.frame X dS dS' t s s' γ β)) * D ^ k :=
        mul_le_mul_of_nonneg_right ((n3_sum_le _ _).trans (Finset.sum_le_sum fun γ _ =>
          (n3_mul_le _ _).trans (mul_le_mul_of_nonneg_right (b2 γ) (n3_nonneg _)))) hDk.le
    _ = ∑ γ : LieIdx N, 3 * YMFlow.Lib.Taylor.cA (adMat X) * (wS (N := N) dS (s, α) * wS (N := N) dS' (s', β)) ^ 4 *
          (n3 (tT fun t => F.frame X dS dS' t s s' γ β) * D ^ k) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ => by ring
    _ ≤ ∑ _γ : LieIdx N, 3 * YMFlow.Lib.Taylor.cA (adMat X) * (wS (N := N) dS (s, α) * wS (N := N) dS' (s', β)) ^ 4 * (3 * |C|) :=
        Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (b1 γ) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- A kernel decaying faster than every power in the distance, up to a fixed power of the weights, is `LL`. -/
theorem ll_of_dist {dS : SiteData S} {dS' : SiteData S'} {A : S × LieIdx N → S' × LieIdx N → T3} {m : ℕ}
    (h : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p q, n3 (A p q) * dd (dS.pos p.1) (dS'.pos q.1) ^ k ≤
      C * (wS dS p * wS dS' q) ^ m) : LL (wS dS) (wS dS') A := by
  refine ⟨fun K => ?_, fun K => ?_⟩
  · obtain ⟨C, hC, h1⟩ := h (m + K)
    refine ⟨m + (m + K), C, hC, fun p q => ?_⟩
    have hd := one_le_dd (dS.pos p.1) (dS'.pos q.1)
    have hp := wS_one_le dS p
    have hq := wS_one_le dS' q
    have hk : 0 < dd (dS.pos p.1) (dS'.pos q.1) ^ (m + K) := by positivity
    have h2 : wS dS' q ^ (m + K) ≤ wS dS p ^ (m + K) * dd (dS.pos p.1) (dS'.pos q.1) ^ (m + K) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS'.pos q.1)]) (w_le_dd _ _) _
    refine le_of_mul_le_mul_right ?_ hk
    calc n3 (A p q) * wS dS' q ^ K * dd (dS.pos p.1) (dS'.pos q.1) ^ (m + K)
        = n3 (A p q) * dd (dS.pos p.1) (dS'.pos q.1) ^ (m + K) * wS dS' q ^ K := by ring
      _ ≤ C * (wS dS p * wS dS' q) ^ m * wS dS' q ^ K := mul_le_mul_of_nonneg_right (h1 p q) (by positivity)
      _ = C * wS dS p ^ m * wS dS' q ^ (m + K) := by ring
      _ ≤ C * wS dS p ^ m * (wS dS p ^ (m + K) * dd (dS.pos p.1) (dS'.pos q.1) ^ (m + K)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  · obtain ⟨C, hC, h1⟩ := h (m + K)
    refine ⟨m + (m + K), C, hC, fun q p => ?_⟩
    have hd := one_le_dd (dS.pos p.1) (dS'.pos q.1)
    have hp := wS_one_le dS p
    have hq := wS_one_le dS' q
    have hk : 0 < dd (dS.pos p.1) (dS'.pos q.1) ^ (m + K) := by positivity
    have h2 : wS dS p ^ (m + K) ≤ wS dS' q ^ (m + K) * dd (dS.pos p.1) (dS'.pos q.1) ^ (m + K) := by
      rw [← mul_pow, dd_comm]; exact pow_le_pow_left₀ (by linarith [YMFlow.Lib.Misc.enorm4_nonneg (dS.pos p.1)]) (w_le_dd _ _) _
    refine le_of_mul_le_mul_right ?_ hk
    calc n3 (A p q) * wS dS p ^ K * dd (dS.pos p.1) (dS'.pos q.1) ^ (m + K)
        = n3 (A p q) * dd (dS.pos p.1) (dS'.pos q.1) ^ (m + K) * wS dS p ^ K := by ring
      _ ≤ C * (wS dS p * wS dS' q) ^ m * wS dS p ^ K := mul_le_mul_of_nonneg_right (h1 p q) (by positivity)
      _ = C * wS dS' q ^ m * wS dS p ^ (m + K) := by ring
      _ ≤ C * wS dS' q ^ m * (wS dS' q ^ (m + K) * dd (dS.pos p.1) (dS'.pos q.1) ^ (m + K)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring

theorem ll_of_rapid {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (h : F.RapidDecay X dS dS') : LL (wS dS) (wS dS') (tl F.lab) := ll_of_dist (rapid_bound h)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {N : ℕ} {Fs Gs C CG C0 D0 : Type}

/-- A family over a finite type times a type. -/
theorem sm_fin_prod {ι κ : Type} [Fintype ι] {f : ι × κ → T3} (h : ∀ i, Sm fun k => f (i, k)) : Sm f := by
  refine (summable_prod_of_nonneg fun p => n3_nonneg _).2 ⟨h, Summable.of_finite⟩

theorem tsum_fin_prod {ι κ : Type} [Fintype ι] {f : ι × κ → T3} (h : ∀ i, Sm fun k => f (i, k)) :
    ∑' p, f p = ∑ i, ∑' k, f (i, k) := by rw [(sm_fin_prod h).tsum_prod, tsum_fintype]

/-- The data of a space of fields which enter the proof of `WardOn`. -/
structure SpOk (X : Lie N) (dF : SiteData Fs) (dG : SiteData Gs)
    (S : LoopSpace (Fs × LieIdx N) (Gs × LieIdx N) C CG) (Kk : TKer N Fs Fs) (D : TKer N Fs Gs)
    (supp : Gs × LieIdx N → Finset (Fs × LieIdx N))
    (CC : Gs × LieIdx N → Gs × LieIdx N → Gs × LieIdx N → T3) (c0 : C0 → Fs) (e : C ≃ C0 × LieIdx N) (d0 : D0 → Gs)
    (e' : CG ≃ D0 × LieIdx N) : Prop where
  ok : (VD.ofS S (wS dF) (wS dG) supp CC).Ok
  okb : (VD.ofS S (wS dF) (wS dG) supp CC).Okb
  w1 : Vg (wS dF) (VD.ofS S (wS dF) (wS dG) supp CC).W1
  hK : tl Kk.lab = (VD.ofS S (wS dF) (wS dG) supp CC).K
  hD : tl D.lab = (VD.ofS S (wS dF) (wS dG) supp CC).D
  sF : SOk dF
  sG : SOk dG
  cov : ∀ u, (VD.ofS S (wS dF) (wS dG) supp CC).Cov (Um (dF.shift u) (Rm X dF u)) (Us (dF.shift u))
    (Um (dG.shift u) (Rm X dG u)) (Us (dG.shift u))
  hc : IsCell C0 dF.shift S.cell c0 e
  hd : IsCell D0 dG.shift S.gcell d0 e'

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {N : ℕ} {Fs Gs C CG C0 D0 : Type}
variable {X : Lie N} {dF : SiteData Fs} {dG : SiteData Gs} {S : LoopSpace (Fs × LieIdx N) (Gs × LieIdx N) C CG}
  {Kk : TKer N Fs Fs} {D : TKer N Fs Gs} {supp : Gs × LieIdx N → Finset (Fs × LieIdx N)}
  {CC : Gs × LieIdx N → Gs × LieIdx N → Gs × LieIdx N → T3} {c0 : C0 → Fs} {e : C ≃ C0 × LieIdx N} {d0 : D0 → Gs}
  {e' : CG ≃ D0 × LieIdx N}

theorem nn_gg_ll {α β γ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} (hw : IsWt w) (hv : IsWt v) (hz : IsWt z)
    {A : α → β → T3} {B : β → γ → T3} (hA : GG w v A) (hB : LL v z B) (p : α) (q : γ) :
    Summable fun r => n3 (A p r) * n3 (B r q) := nn_vg_vd hv (hA.row hw p) (hB.col hz q)

theorem nn_ll_gg {α β γ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} (hw : IsWt w) (hv : IsWt v) (hz : IsWt z)
    {A : α → β → T3} {B : β → γ → T3} (hA : LL w v A) (hB : GG v z B) (p : α) (q : γ) :
    Summable fun r => n3 (A p r) * n3 (B r q) := nn_vd_vg hv (hA.row hw p) (hB.col hz q)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.SpOk

variable {N : ℕ} {Fs Gs C CG C0 D0 : Type}
variable {X : Lie N} {dF : SiteData Fs} {dG : SiteData Gs} {S : LoopSpace (Fs × LieIdx N) (Gs × LieIdx N) C CG}
  {Kk : TKer N Fs Fs} {D : TKer N Fs Gs} {supp : Gs × LieIdx N → Finset (Fs × LieIdx N)}
  {CC : Gs × LieIdx N → Gs × LieIdx N → Gs × LieIdx N → T3} {c0 : C0 → Fs} {e : C ≃ C0 × LieIdx N} {d0 : D0 → Gs}
  {e' : CG ≃ D0 × LieIdx N}

/-- A pair of the statement is a pair of matrices. -/
theorem isP [DecidableEq Fs] [DecidableEq Gs] (h : SpOk X dF dG S Kk D supp CC c0 e d0 e') {Lu : Pt ℤ → Prop}
    {G : TKer N Fs Fs} {Nk : TKer N Gs Fs} (hp : IsPairS X Lu dF dG Kk D TKer.one G Nk) :
    (VD.ofS S (wS dF) (wS dG) supp CC).IsP (tl G.lab) (tl Nk.lab) := by
  obtain ⟨p1, _, _, _, p5, _, _, _, p9, _, _, _, _, p14, p15, _⟩ := hp
  have hF := h.ok.hF
  have hG := h.ok.hG
  have g := gg_of_poly p5
  have n := gg_of_poly p9
  have nK : NN G Kk := fun p q => by rw [h.hK]; exact nn_gg_ll hF hF hF g h.ok.K_ll p q
  have nD : NN D Nk := fun p q => by rw [h.hD]; exact nn_ll_gg hF hG hF h.ok.D_ll n p q
  have nN : NN Nk D := fun p q => by rw [h.hD]; exact nn_gg_ll hG hF hG n h.ok.D_ll p q
  refine ⟨g, fun i j => T3.ext fun m => ?_, n, fun i j => ?_, ?_⟩
  · exact congrFun (congrFun (p1 m j.1 i.1) i.2) j.2
  · have k := congrArg (fun F : TKer N Fs Fs => tl F.lab) p14
    have k2 : tl (G.mul Kk + D.mul Nk).lab = fun i j => tl (G.mul Kk).lab i j + tl (D.mul Nk).lab i j := rfl
    have k3 : (fun i j => tl (G.mul Kk).lab i j + tl (D.mul Nk).lab i j) =
        @I3 _ (fun a b => Classical.propDecidable (a = b)) := (k2.symm.trans k).trans one_lab
    rw [nK.mul_lab, nD.mul_lab, h.hK, h.hD] at k3
    exact congrFun (congrFun k3 i) j
  · have k := congrArg (fun F : TKer N Gs Gs => tl F.lab) p15
    have k3 : tl (Nk.mul D).lab = @I3 _ (fun a b => Classical.propDecidable (a = b)) := k.trans one_lab
    rw [nN.mul_lab, h.hD] at k3
    exact k3

/-- A kernel covariant under all magnetic translations is covariant as a matrix. -/
theorem covP [DecidableEq Fs] (h : SpOk X dF dG S Kk D supp CC c0 e d0 e') {Ig : TKer N Gs Gs}
    {G : TKer N Fs Fs} {Nk : TKer N Gs Fs} (hp : IsPairS X (fun _ => True) dF dG Kk D Ig G Nk) (u : Pt ℤ) :
    VD.CovP (Um (dF.shift u) (Rm X dF u)) (Um (dG.shift u) (Rm X dG u)) (tl G.lab) (tl Nk.lab) := by
  exact ⟨mag_itw X hp.2.1 trivial (h.sF.bij u), mag_itw X hp.2.2.2.2.2.1 trivial (h.sG.bij u)⟩

theorem sm_b (h : SpOk X dF dG S Kk D supp CC c0 e d0 e') {M : TKer N Gs Fs}
    (m : GG (wS dG) (wS dF) (tl M.lab)) (i : Fs × LieIdx N) :
    Sm fun p : (Fs × LieIdx N) × (Gs × LieIdx N) =>
      (VD.ofS S (wS dF) (wS dG) supp CC).D1 p.1 i p.2 * tl M.lab p.2 p.1 :=
  (congrArg Sm (funext fun _ => mul_comm _ _)).mp (sm_tr h.ok.hG h.ok.hF m (h.ok.H_dd i)).swap

theorem wardBg_mk (h : SpOk X dF dG S Kk D supp CC c0 e d0 e') {M : TKer N Gs Fs}
    (m : GG (wS dG) (wS dF) (tl M.lab)) (j : Fs × LieIdx N) :
    T3.mk (YMFlow.M3.wardBg S.toLoopGauge M.lab j) = (VD.ofS S (wS dF) (wS dG) supp CC).bM (tl M.lab) j := by
  refine T3.ext fun n => ?_
  refine (tsum_of_sm (n := n) (h.sm_b m j) fun p => T3.coefProd_two _ _ n).trans ?_
  refine congrArg (fun a : T3 => a n) (Eq.trans ?_ (L_eq h.ok.hG h.ok.hF m (h.ok.H_dd j)).symm)
  rw [← (Equiv.prodComm (Gs × LieIdx N) (Fs × LieIdx N)).tsum_eq]
  exact tsum_congr fun p => mul_comm _ _

/-- The part of `WardOn` for a variation of polynomial growth. -/
theorem gen (h : SpOk X dF dG S Kk D supp CC c0 e d0 e') {G : TKer N Fs Fs} {Nk : TKer N Gs Fs}
    (hp : (VD.ofS S (wS dF) (wS dG) supp CC).IsP (tl G.lab) (tl Nk.lab)) {M : TKer N Gs Fs}
    (hM : M.PairSymm X dG dF) :
    NN D M ∧ NN M.adj D.adj ∧ NN M Kk ∧
      ∀ (i : Fs × LieIdx N) (n : Fin 3),
        Summable (fun p : (Fs × LieIdx N) × (Gs × LieIdx N) =>
          |coefProd ![S.dV 1 ![p.1] i p.2, fun m => M.lab m p.2 p.1] n|) ∧
        Summable (fun j : Fs × LieIdx N => |coefProd ![fun m => Kk.lab m i j, YMFlow.M3.wardBg S.toLoopGauge M.lab j] n|) ∧
        Summable (fun p : (Fs × LieIdx N) × (Fs × LieIdx N) =>
          |coefProd ![fun m => (G - D.mul M - M.adj.mul D.adj).lab m p.1 p.2, S.phiV 3 ![i, p.2, p.1]] n|) ∧
        Summable (fun p : (Gs × LieIdx N) × (Fs × LieIdx N) =>
          |coefProd ![fun m => (Nk + M.mul Kk).lab m p.1 p.2, S.dV 1 ![i] p.2 p.1] n|) ∧
        S.tadpole (G - D.mul M - M.adj.mul D.adj).lab (Nk + M.mul Kk).lab i n =
          S.tadpole G.lab Nk.lab i n +
            ∑' j : Fs × LieIdx N, coefProd ![fun m => Kk.lab m i j, YMFlow.M3.wardBg S.toLoopGauge M.lab j] n := by
  have hF := h.ok.hF
  have hG := h.ok.hG
  have m := gg_of_poly hM.2.2.2
  have nD : NN D M := fun p q => by rw [h.hD]; exact nn_ll_gg hF hG hF h.ok.D_ll m p q
  have nA : NN M.adj D.adj := fun p q => by
    rw [adj_lab, adj_lab, h.hD]; exact nn_gg_ll hF hG hF m.tp h.ok.D_ll.tp p q
  have nK : NN M Kk := fun p q => by rw [h.hK]; exact nn_gg_ll hG hF hF m h.ok.K_ll p q
  have eG : tl (G - D.mul M - M.adj.mul D.adj).lab = fun a b => tl G.lab a b -
      mm (VD.ofS S (wS dF) (wS dG) supp CC).D (tl M.lab) a b -
      mm (VD.ofS S (wS dF) (wS dG) supp CC).D (tl M.lab) b a := by
    have q : tl (M.adj.mul D.adj).lab = tp (mm (VD.ofS S (wS dF) (wS dG) supp CC).D (tl M.lab)) := by
      rw [nA.mul_lab, adj_lab, adj_lab, tp_mm, h.hD]
    funext a b
    show tl G.lab a b - tl (D.mul M).lab a b - tl (M.adj.mul D.adj).lab a b = _
    rw [q, nD.mul_lab, h.hD]; rfl
  have eN : tl (Nk + M.mul Kk).lab = fun φ a => tl Nk.lab φ a +
      mm (tl M.lab) (VD.ofS S (wS dF) (wS dG) supp CC).K φ a := by
    funext a b
    show tl Nk.lab a b + tl (M.mul Kk).lab a b = _
    rw [nK.mul_lab, h.hK]
  have gDM : GG (wS dF) (wS dF) (mm (VD.ofS S (wS dF) (wS dG) supp CC).D (tl M.lab)) :=
    h.ok.D_ll.mm_gg hF hG hF m
  have gG' : GG (wS dF) (wS dF) (tl (G - D.mul M - M.adj.mul D.adj).lab) := by
    rw [eG]; exact (hp.G_gg.sub hF hF gDM).sub hF hF gDM.tp
  have gN' : GG (wS dG) (wS dF) (tl (Nk + M.mul Kk).lab) := by
    rw [eN]; exact hp.N_gg.add hG hF (m.mm_ll hG hF hF h.ok.K_ll)
  have sb := h.sm_b m
  have eb := h.wardBg_mk m
  have eK : ∀ i j (n : Fin 3), coefProd ![fun m => Kk.lab m i j, YMFlow.M3.wardBg S.toLoopGauge M.lab j] n =
      ((VD.ofS S (wS dF) (wS dG) supp CC).K i j * (VD.ofS S (wS dF) (wS dG) supp CC).bM (tl M.lab) j) n :=
    fun i j n => by
      rw [T3.coefProd_two, eb, ← h.hK]; rfl
  have sK : ∀ i, Sm fun j => (VD.ofS S (wS dF) (wS dG) supp CC).K i j *
      (VD.ofS S (wS dF) (wS dG) supp CC).bM (tl M.lab) j := fun i => (h.ok.sum_K_H i m).1
  refine ⟨nD, nA, nK, fun i n => ⟨abs_of_sm (sb i) fun p => T3.coefProd_two _ _ n, abs_of_sm (sK i) fun j => eK i j n,
    abs_of_sm (tadG_sm h.ok gG' i) fun p => T3.coefProd_two _ _ n,
    abs_of_sm (tadN_sm h.ok gN' i) fun p => T3.coefProd_two _ _ n, ?_⟩⟩
  rw [tadpole_eq h.ok gG' gN', tadpole_eq h.ok hp.G_gg hp.N_gg, eG, eN, hp.var h.ok m,
    tsum_of_sm (n := n) (sK i) fun j => eK i j n]
  rfl

/-- The part of `WardOn` for a rapidly decaying variation: (e.var). -/
theorem rap [Fintype C] [Fintype CG] [Fintype C0] [Fintype D0]
    (h : SpOk X dF dG S Kk D supp CC c0 e d0 e') {G : TKer N Fs Fs} {Nk : TKer N Gs Fs}
    (hp : (VD.ofS S (wS dF) (wS dG) supp CC).IsP (tl G.lab) (tl Nk.lab))
    (hcp : ∀ u, VD.CovP (Um (dF.shift u) (Rm X dF u)) (Um (dG.shift u) (Rm X dG u)) (tl G.lab) (tl Nk.lab))
    {M : TKer N Gs Fs} (hM : M.PairSymm X dG dF) (hr : M.RapidDecay X dG dF) :
    YMFlow.M3.FunctionalVarAbsConv S G.lab Nk.lab (-(D.mul M) - M.adj.mul D.adj).lab (M.mul Kk).lab ∧ ∀ n : Fin 3,
      S.functionalVar G.lab Nk.lab (-(D.mul M) - M.adj.mul D.adj).lab (M.mul Kk).lab n =
        ∑' c : C, coefProd ![fun m => S.tadpole G.lab Nk.lab (S.cell c) m,
          YMFlow.M3.wardBg S.toLoopGauge M.lab (S.cell c)] n := by
  have hF := h.ok.hF
  have hG := h.ok.hG
  have l : LL (wS dG) (wS dF) (tl M.lab) := ll_of_rapid hr
  have m := gg_of_poly hM.2.2.2
  obtain ⟨nD, nA, nK, _⟩ := h.gen hp hM
  set v := VD.ofS S (wS dF) (wS dG) supp CC with hv
  have eG : tl (-(D.mul M) - M.adj.mul D.adj).lab = fun a b => -mm v.D (tl M.lab) a b - mm v.D (tl M.lab) b a := by
    have q : tl (M.adj.mul D.adj).lab = tp (mm v.D (tl M.lab)) := by
      rw [nA.mul_lab, adj_lab, adj_lab, tp_mm, h.hD]
    funext a b
    show -tl (D.mul M).lab a b - tl (M.adj.mul D.adj).lab a b = _
    rw [q, nD.mul_lab, h.hD]; rfl
  have eN : tl (M.mul Kk).lab = mm (tl M.lab) v.K := by rw [nK.mul_lab, h.hK]
  have lDM : LL (wS dF) (wS dF) (mm v.D (tl M.lab)) := h.ok.D_ll.mm_ll hF hG hF l
  have lMK : LL (wS dG) (wS dF) (mm (tl M.lab) v.K) := l.mm_ll hG hF hF h.ok.K_ll
  have hS := hp.Sig_gg h.ok h.okb
  have hY := hp.Y_gg h.ok h.okb
  -- the two traces
  have s1 : Sm fun p : C × (Fs × LieIdx N) => v.Sig (tl G.lab) (tl Nk.lab) (S.cell p.1) p.2 *
      (-mm v.D (tl M.lab) p.2 (S.cell p.1) - mm v.D (tl M.lab) (S.cell p.1) p.2) := by
    refine sm_fin_prod fun c => ?_
    have a1 := sm_vg_vd hF (hS.row hF (S.cell c)) (lDM.col hF (S.cell c))
    have a2 := sm_vg_vd hF (hS.row hF (S.cell c)) (lDM.row hF (S.cell c))
    refine (congrArg Sm (funext fun j => ?_)).mp (a1.neg.sub a2)
    ring
  have s2 : Sm fun p : CG × (Fs × LieIdx N) => mm (tl M.lab) v.K (S.gcell p.1) p.2 *
      v.Y (tl G.lab) (tl Nk.lab) p.2 (S.gcell p.1) :=
    sm_fin_prod fun c => sm_vd_vg hF (lMK.row hG (S.gcell c)) (hY.col hG (S.gcell c))
  have k1 : ∀ (p : C × (Fs × LieIdx N)) (n : Fin 3), coefProd ![fun m => S.cutSigma G.lab Nk.lab (S.cell p.1) p.2 m,
      fun m => (-(D.mul M) - M.adj.mul D.adj).lab m p.2 (S.cell p.1)] n =
      (v.Sig (tl G.lab) (tl Nk.lab) (S.cell p.1) p.2 *
        (-mm v.D (tl M.lab) p.2 (S.cell p.1) - mm v.D (tl M.lab) (S.cell p.1) p.2)) n := fun p n => by
    rw [T3.coefProd_two, cutSigma_mk h.ok hp.G_gg hp.N_gg]
    exact congrArg (fun a : T3 => (v.Sig (tl G.lab) (tl Nk.lab) (S.cell p.1) p.2 * a) n)
      (congrFun (congrFun eG p.2) (S.cell p.1))
  have k2 : ∀ (p : CG × (Fs × LieIdx N)) (n : Fin 3), coefProd ![fun m => (M.mul Kk).lab m (S.gcell p.1) p.2,
      fun m => S.cutY G.lab Nk.lab p.2 (S.gcell p.1) m] n =
      (mm (tl M.lab) v.K (S.gcell p.1) p.2 * v.Y (tl G.lab) (tl Nk.lab) p.2 (S.gcell p.1)) n := fun p n => by
    rw [T3.coefProd_two, cutY_mk h.ok hp.G_gg hp.G_symm hp.N_gg]
    exact congrArg (fun a : T3 => (a * v.Y (tl G.lab) (tl Nk.lab) p.2 (S.gcell p.1)) n)
      (congrFun (congrFun eN (S.gcell p.1)) p.2)
  refine ⟨fun n => ⟨abs_of_sm s1 fun p => k1 p n, abs_of_sm s2 fun p => k2 p n⟩, fun n => ?_⟩
  have g : v.Geo dF.shift (Rm X dF) dG.shift (Rm X dG) := ⟨h.sF.neg, h.sG.neg, Rm_l X dF, Rm_l X dG, h.cov⟩
  have ev := hp.evar h.ok h.okb h.w1 g hcp l (fun u => mag_itw X hM.1 trivial (h.sG.bij u)) h.hc h.hd
  have r1 := (tsum_of_sm (n := n) s1 fun p => k1 p n).trans (congrArg (fun a : T3 => a n)
    (tsum_fin_prod fun c => s1.fst c))
  have r2 := (tsum_of_sm (n := n) s2 fun p => k2 p n).trans (congrArg (fun a : T3 => a n)
    (tsum_fin_prod fun c => s2.fst c))
  unfold LoopSpace.functionalVar
  rw [r1, r2, tsum_fintype]
  refine (congrArg (fun a : T3 => a n) ev).trans ?_
  rw [T3.finset_sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [T3.coefProd_two, tadpole_mk h.ok hp.G_gg hp.N_gg, h.wardBg_mk m]

/-- **`WardOn` from the bundle of a space.** -/
theorem wardOn [DecidableEq Fs] [DecidableEq Gs] [Fintype C] [Fintype CG] [Fintype C0] [Fintype D0]
    (h : SpOk X dF dG S Kk D supp CC c0 e d0 e') {IsPr : TKer N Fs Fs → TKer N Gs Fs → Prop}
    (hI : ∀ G Nk, IsPr G Nk → IsPairS X (fun _ => True) dF dG Kk D TKer.one G Nk) :
    YMFlow.M3.WardOn X dF dG S Kk D IsPr := by
  intro G Nk hp0
  have hp1 := hI G Nk hp0
  have hp := h.isP hp1
  refine ⟨wardAbsConv_of h.ok hp, wardIds_of h.ok hp, fun M hM => ?_⟩
  obtain ⟨nD, nA, nK, hg⟩ := h.gen hp hM
  exact ⟨nD.mulSummable, nA.mulSummable, nK.mulSummable, hg, fun hr => h.rap hp (fun u => h.covP hp1 u) hM hr⟩

end YMFlow.Lib.Ward.SpOk

namespace YMFlow.Lib.Ward

/-- `x` decays faster than every power of `D`, up to a fixed power of `w₀`. -/
def Dec {α : Type} (x : α → T3) (D w0 : α → ℝ) : Prop :=
  ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, n3 (x a) * D a ^ K ≤ C * w0 a ^ m

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.Dec

/-- The change of the external label. -/
theorem univ {α : Type} {x : α → T3} {D w0 w' t1 t2 : α → ℝ} (h : Dec x D w0) (hD : ∀ a, 1 ≤ D a)
    (h0 : ∀ a, 0 ≤ w0 a) (hw : ∀ a, 1 ≤ w' a) (p1 : ∀ a, 0 ≤ t1 a) (p2 : ∀ a, 0 ≤ t2 a) (k0 : ∀ a, w0 a ≤ w' a * D a)
    (k1 : ∀ a, t1 a ≤ w' a * D a) (k2 : ∀ a, t2 a ≤ w' a * D a) (K : ℕ) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, n3 (x a) * (t1 a ^ K * t2 a ^ K) ≤ C * w' a ^ m := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨C, hC, h1⟩ := hm (2 * K + m)
  refine ⟨m + 2 * K, C, hC, fun a => ?_⟩
  have d := hD a
  have w := hw a
  have hDm : 0 < D a ^ m := by positivity
  have e1 : n3 (x a) * D a ^ (2 * K) ≤ C * w' a ^ m := by
    refine le_of_mul_le_mul_right ?_ hDm
    calc n3 (x a) * D a ^ (2 * K) * D a ^ m = n3 (x a) * D a ^ (2 * K + m) := by ring
      _ ≤ C * w0 a ^ m := h1 a
      _ ≤ C * (w' a * D a) ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 a) (k0 a) m) hC
      _ = _ := by ring
  have e2 : t1 a ^ K * t2 a ^ K ≤ (w' a * D a) ^ K * (w' a * D a) ^ K :=
    mul_le_mul (pow_le_pow_left₀ (p1 a) (k1 a) K) (pow_le_pow_left₀ (p2 a) (k2 a) K) (pow_nonneg (p2 a) K)
      (by positivity)
  calc n3 (x a) * (t1 a ^ K * t2 a ^ K) ≤ n3 (x a) * ((w' a * D a) ^ K * (w' a * D a) ^ K) :=
        mul_le_mul_of_nonneg_left e2 (n3_nonneg _)
    _ = n3 (x a) * D a ^ (2 * K) * w' a ^ (2 * K) := by ring
    _ ≤ C * w' a ^ m * w' a ^ (2 * K) := mul_le_mul_of_nonneg_right e1 (by positivity)
    _ = _ := by ring

end YMFlow.Lib.Ward.Dec

namespace YMFlow.Lib.Ward

variable {F Gp : Type}

/-- The bounds of all vertices by the distances. -/
structure Str (v : VD F Gp) (pF : F → Dir → ℝ) (pG : Gp → Dir → ℝ) : Prop where
  wF : ∀ i, v.wF i = 1 + enorm4 (pF i)
  wG : ∀ φ, v.wG φ = 1 + enorm4 (pG φ)
  K : Dec (fun p : F × F => v.K p.1 p.2) (fun p => dd (pF p.1) (pF p.2)) fun p => v.wF p.1
  D : Dec (fun p : F × Gp => v.D p.1 p.2) (fun p => dd (pF p.1) (pG p.2)) fun p => v.wF p.1
  S : Dec (fun p : F × F × F => v.S p.1 p.2.1 p.2.2) (fun p => dd (pF p.1) (pF p.2.1) * dd (pF p.1) (pF p.2.2))
    fun p => v.wF p.1
  V4 : Dec (fun p : F × F × F × F => v.V4 p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => dd (pF p.1) (pF p.2.1) * dd (pF p.1) (pF p.2.2.1) * dd (pF p.1) (pF p.2.2.2)) fun p => v.wF p.1
  D1 : Dec (fun p : F × F × Gp => v.D1 p.1 p.2.1 p.2.2) (fun p => dd (pF p.1) (pF p.2.1) * dd (pF p.1) (pG p.2.2))
    fun p => v.wF p.1
  D2 : Dec (fun p : F × F × F × Gp => v.D2 p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => dd (pF p.1) (pF p.2.1) * dd (pF p.1) (pF p.2.2.1) * dd (pF p.1) (pG p.2.2.2)) fun p => v.wF p.1
  W2 : Dec (fun p : F × F => v.W2 p.1 p.2) (fun p => dd (pF p.1) (pF p.2)) fun p => v.wF p.1
  CC : Dec (fun p : Gp × Gp × Gp => v.CC p.1 p.2.1 p.2.2) (fun p => dd (pG p.1) (pG p.2.1) * dd (pG p.1) (pG p.2.2))
    fun p => v.wG p.1

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.Str

variable {F Gp : Type}
variable {v : VD F Gp} {pF : F → Dir → ℝ} {pG : Gp → Dir → ℝ} (h : Str v pF pG)
include h

theorem F1 (i : F) : 1 ≤ v.wF i := by rw [h.wF]; linarith [YMFlow.Lib.Misc.enorm4_nonneg (pF i)]

theorem G1 (φ : Gp) : 1 ≤ v.wG φ := by rw [h.wG]; linarith [YMFlow.Lib.Misc.enorm4_nonneg (pG φ)]

theorem FF (i j : F) : v.wF j ≤ v.wF i * dd (pF i) (pF j) := by rw [h.wF, h.wF]; exact w_le_dd _ _

theorem FG (i : F) (φ : Gp) : v.wG φ ≤ v.wF i * dd (pF i) (pG φ) := by rw [h.wF, h.wG]; exact w_le_dd _ _

theorem GF (i : F) (φ : Gp) : v.wF i ≤ v.wG φ * dd (pF i) (pG φ) := by
  rw [h.wF, h.wG, dd_comm]; exact w_le_dd _ _

theorem GG' (φ ψ : Gp) : v.wG ψ ≤ v.wG φ * dd (pG φ) (pG ψ) := by rw [h.wG, h.wG]; exact w_le_dd _ _

theorem FF' (i j : F) : v.wF i ≤ v.wF j * dd (pF i) (pF j) := by rw [dd_comm]; exact h.FF j i

end YMFlow.Lib.Ward.Str

namespace YMFlow.Lib.Ward

variable {F Gp : Type}

/-- `a ≤ wd` and `d ≤ D` give `a ≤ wD`. -/
theorem le_up {a w d D : ℝ} (h : a ≤ w * d) (hw : 0 ≤ w) (hd : d ≤ D) : a ≤ w * D :=
  h.trans (mul_le_mul_of_nonneg_left hd hw)

/-- `a ≤ w₀e`, `w₀ ≤ w'd` give `a ≤ w'(de)`. -/
theorem le_up2 {a w0 w' d e D : ℝ} (h : a ≤ w0 * e) (h0 : w0 ≤ w' * d) (he : 0 ≤ e) (hw : 0 ≤ w') (hd : d * e ≤ D) :
    a ≤ w' * D :=
  h.trans ((mul_le_mul_of_nonneg_right h0 he).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd hw))

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

/-- `LL` from a bound by the distance. -/
theorem ll_of_dec {α β : Type} {w : α → ℝ} {v : β → ℝ} {A : α → β → T3} {d : α → β → ℝ}
    (h : Dec (fun p : α × β => A p.1 p.2) (fun p => d p.1 p.2) fun p => w p.1) (hd : ∀ a b, 1 ≤ d a b)
    (hw : ∀ a, 1 ≤ w a) (hv : ∀ b, 1 ≤ v b) (h1 : ∀ a b, v b ≤ w a * d a b) (h2 : ∀ a b, w a ≤ v b * d a b) :
    LL w v A := by
  have w0 : ∀ a, 0 ≤ w a := fun a => zero_le_one.trans (hw a)
  have v0 : ∀ b, 0 ≤ v b := fun b => zero_le_one.trans (hv b)
  refine ⟨fun K => ?_, fun K => ?_⟩
  · obtain ⟨m, C, hC, k⟩ := h.univ (w' := fun p => w p.1) (t1 := fun p => v p.2) (t2 := fun _ => 1)
      (fun p => hd p.1 p.2) (fun p => w0 _) (fun p => hw _) (fun p => v0 _) (fun _ => zero_le_one)
      (fun p => le_mul_of_one_le_right (w0 _) (hd _ _)) (fun p => h1 _ _) (fun p => one_le_mul_of_one_le_of_one_le (hw _) (hd _ _)) K
    exact ⟨m, C, hC, fun a b => by simpa only [one_pow, mul_one] using k (a, b)⟩
  · obtain ⟨m, C, hC, k⟩ := h.univ (w' := fun p => v p.2) (t1 := fun p => w p.1) (t2 := fun _ => 1)
      (fun p => hd p.1 p.2) (fun p => w0 _) (fun p => hv _) (fun p => w0 _) (fun _ => zero_le_one)
      (fun p => h2 _ _) (fun p => h2 _ _) (fun p => one_le_mul_of_one_le_of_one_le (hv _) (hd _ _)) K
    exact ⟨m, C, hC, fun b a => by simpa only [one_pow, mul_one] using k (a, b)⟩

theorem one_le_mul3 {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) : 1 ≤ a * b * c :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc

/-- Factors of products of numbers `≥ 1`. -/
theorem fac2 {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a ≤ a * b ∧ b ≤ a * b :=
  ⟨le_mul_of_one_le_right (by linarith) hb, le_mul_of_one_le_left (by linarith) ha⟩

theorem fac3 {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a ≤ a * b * c ∧ b ≤ a * b * c ∧ c ≤ a * b * c ∧ a * b ≤ a * b * c ∧ a * c ≤ a * b * c ∧ b * c ≤ a * b * c := by
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have h0 : 0 ≤ a * b := by linarith
  have e1 : a * b ≤ a * b * c := le_mul_of_one_le_right h0 hc
  have e2 : a * c ≤ a * b * c := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hb) (by linarith)
  have e3 : b * c ≤ a * b * c := by
    rw [mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) ha
  exact ⟨(fac2 ha hb).1.trans e1, (fac2 ha hb).2.trans e1, (fac2 ha hc).2.trans e2, e1, e2, e3⟩

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {α β γ : Type} {wa : α → ℝ} {wb : β → ℝ} {wc : γ → ℝ} {X : α → β → γ → T3} {d1 : α → β → ℝ}
  {d2 : α → γ → ℝ}

/-- The data of a decaying family with three labels. -/
structure D3H (wa : α → ℝ) (wb : β → ℝ) (wc : γ → ℝ) (X : α → β → γ → T3) (d1 : α → β → ℝ) (d2 : α → γ → ℝ) :
    Prop where
  dec : Dec (fun p : α × β × γ => X p.1 p.2.1 p.2.2) (fun p => d1 p.1 p.2.1 * d2 p.1 p.2.2) fun p => wa p.1
  h1 : ∀ a b, 1 ≤ d1 a b
  h2 : ∀ a c, 1 ≤ d2 a c
  a1 : ∀ a, 1 ≤ wa a
  b1 : ∀ b, 1 ≤ wb b
  c1 : ∀ c, 1 ≤ wc c
  ab : ∀ a b, wb b ≤ wa a * d1 a b
  ba : ∀ a b, wa a ≤ wb b * d1 a b
  ac : ∀ a c, wc c ≤ wa a * d2 a c
  ca : ∀ a c, wa a ≤ wc c * d2 a c

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.D3H

variable {α β γ : Type} {wa : α → ℝ} {wb : β → ℝ} {wc : γ → ℝ} {X : α → β → γ → T3} {d1 : α → β → ℝ}
  {d2 : α → γ → ℝ}
variable (h : D3H wa wb wc X d1 d2)
include h

theorem exta : UD wa wb wc X := fun K => by
  have a0 := fun a => zero_le_one.trans (h.a1 a)
  obtain ⟨m, C, hC, k⟩ := h.dec.univ (w' := fun p => wa p.1) (t1 := fun p => wb p.2.1) (t2 := fun p => wc p.2.2)
    (fun p => one_le_mul_of_one_le_of_one_le (h.h1 _ _) (h.h2 _ _)) (fun p => a0 _) (fun p => h.a1 _)
    (fun p => zero_le_one.trans (h.b1 _)) (fun p => zero_le_one.trans (h.c1 _))
    (fun p => le_mul_of_one_le_right (a0 _) (one_le_mul_of_one_le_of_one_le (h.h1 _ _) (h.h2 _ _)))
    (fun p => le_up (h.ab _ _) (a0 _) (fac2 (h.h1 _ _) (h.h2 _ _)).1)
    (fun p => le_up (h.ac _ _) (a0 _) (fac2 (h.h1 _ _) (h.h2 _ _)).2) K
  exact ⟨m, C, hC, fun a b c => k (a, b, c)⟩

theorem extb : UD wb wa wc fun b a c => X a b c := fun K => by
  have b0 := fun b => zero_le_one.trans (h.b1 b)
  obtain ⟨m, C, hC, k⟩ := h.dec.univ (w' := fun p => wb p.2.1) (t1 := fun p => wa p.1) (t2 := fun p => wc p.2.2)
    (fun p => one_le_mul_of_one_le_of_one_le (h.h1 _ _) (h.h2 _ _)) (fun p => zero_le_one.trans (h.a1 _))
    (fun p => h.b1 _) (fun p => zero_le_one.trans (h.a1 _)) (fun p => zero_le_one.trans (h.c1 _))
    (fun p => le_up (h.ba _ _) (b0 _) (fac2 (h.h1 _ _) (h.h2 _ _)).1)
    (fun p => le_up (h.ba _ _) (b0 _) (fac2 (h.h1 _ _) (h.h2 _ _)).1)
    (fun p => le_up2 (h.ac p.1 _) (h.ba _ _) (zero_le_one.trans (h.h2 _ _)) (b0 _) le_rfl) K
  exact ⟨m, C, hC, fun b a c => k (a, b, c)⟩

theorem extc : UD wc wb wa fun c b a => X a b c := fun K => by
  have c0 := fun c => zero_le_one.trans (h.c1 c)
  obtain ⟨m, C, hC, k⟩ := h.dec.univ (w' := fun p => wc p.2.2) (t1 := fun p => wb p.2.1) (t2 := fun p => wa p.1)
    (fun p => one_le_mul_of_one_le_of_one_le (h.h1 _ _) (h.h2 _ _)) (fun p => zero_le_one.trans (h.a1 _))
    (fun p => h.c1 _) (fun p => zero_le_one.trans (h.b1 _)) (fun p => zero_le_one.trans (h.a1 _))
    (fun p => le_up (h.ca _ _) (c0 _) (fac2 (h.h1 _ _) (h.h2 _ _)).2)
    (fun p => le_up2 (h.ab p.1 _) (h.ca _ _) (zero_le_one.trans (h.h1 _ _)) (c0 _) (le_of_eq (mul_comm _ _)))
    (fun p => le_up (h.ca _ _) (c0 _) (fac2 (h.h1 _ _) (h.h2 _ _)).2) K
  exact ⟨m, C, hC, fun c b a => k (a, b, c)⟩

end YMFlow.Lib.Ward.D3H

namespace YMFlow.Lib.Ward

variable {α β γ δ : Type} {wa : α → ℝ} {wb : β → ℝ} {wc : γ → ℝ} {we : δ → ℝ} {X : α → β → γ → δ → T3}
  {d1 : α → β → ℝ} {d2 : α → γ → ℝ} {d3 : α → δ → ℝ}

/-- The data of a decaying family with four labels. -/
structure D4H (wa : α → ℝ) (wb : β → ℝ) (wc : γ → ℝ) (we : δ → ℝ) (X : α → β → γ → δ → T3) (d1 : α → β → ℝ)
    (d2 : α → γ → ℝ) (d3 : α → δ → ℝ) : Prop where
  dec : Dec (fun p : α × β × γ × δ => X p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => d1 p.1 p.2.1 * d2 p.1 p.2.2.1 * d3 p.1 p.2.2.2) fun p => wa p.1
  h1 : ∀ a b, 1 ≤ d1 a b
  h2 : ∀ a c, 1 ≤ d2 a c
  h3 : ∀ a c, 1 ≤ d3 a c
  a1 : ∀ a, 1 ≤ wa a
  b1 : ∀ b, 1 ≤ wb b
  c1 : ∀ c, 1 ≤ wc c
  e1 : ∀ c, 1 ≤ we c
  ab : ∀ a b, wb b ≤ wa a * d1 a b
  ac : ∀ a c, wc c ≤ wa a * d2 a c
  ca : ∀ a c, wa a ≤ wc c * d2 a c
  ae : ∀ a c, we c ≤ wa a * d3 a c

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.D4H

variable {α β γ δ : Type} {wa : α → ℝ} {wb : β → ℝ} {wc : γ → ℝ} {we : δ → ℝ} {X : α → β → γ → δ → T3}
  {d1 : α → β → ℝ} {d2 : α → γ → ℝ} {d3 : α → δ → ℝ}
variable (h : D4H wa wb wc we X d1 d2 d3)
include h

theorem one (p : α × β × γ × δ) : 1 ≤ d1 p.1 p.2.1 * d2 p.1 p.2.2.1 * d3 p.1 p.2.2.2 :=
  one_le_mul3 (h.h1 _ _) (h.h2 _ _) (h.h3 _ _)

theorem fac (p : α × β × γ × δ) : d1 p.1 p.2.1 ≤ d1 p.1 p.2.1 * d2 p.1 p.2.2.1 * d3 p.1 p.2.2.2 ∧
    d2 p.1 p.2.2.1 ≤ d1 p.1 p.2.1 * d2 p.1 p.2.2.1 * d3 p.1 p.2.2.2 ∧
    d3 p.1 p.2.2.2 ≤ d1 p.1 p.2.1 * d2 p.1 p.2.2.1 * d3 p.1 p.2.2.2 ∧
    d1 p.1 p.2.1 * d2 p.1 p.2.2.1 ≤ d1 p.1 p.2.1 * d2 p.1 p.2.2.1 * d3 p.1 p.2.2.2 :=
  have k := fac3 (h.h1 p.1 p.2.1) (h.h2 p.1 p.2.2.1) (h.h3 p.1 p.2.2.2)
  ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1⟩

theorem extab : UD (fun p : α × β => wa p.1 * wb p.2) wc we fun p => X p.1 p.2 := fun K => by
  have a0 := fun a => zero_le_one.trans (h.a1 a)
  have hp : ∀ p : α × β × γ × δ, wa p.1 ≤ wa p.1 * wb p.2.1 := fun p => le_mul_of_one_le_right (a0 _) (h.b1 _)
  have n : ∀ p : α × β × γ × δ, 0 ≤ wa p.1 * wb p.2.1 := fun p => mul_nonneg (a0 _) (zero_le_one.trans (h.b1 _))
  obtain ⟨m, C, hC, k⟩ := h.dec.univ (w' := fun p => wa p.1 * wb p.2.1) (t1 := fun p => wc p.2.2.1)
    (t2 := fun p => we p.2.2.2) h.one (fun p => a0 _) (fun p => one_le_mul_of_one_le_of_one_le (h.a1 _) (h.b1 _))
    (fun p => zero_le_one.trans (h.c1 _)) (fun p => zero_le_one.trans (h.e1 _))
    (fun p => (hp p).trans (le_mul_of_one_le_right (n p) (h.one p)))
    (fun p => le_up ((h.ac p.1 _).trans (mul_le_mul_of_nonneg_right (hp p) (zero_le_one.trans (h.h2 _ _)))) (n p)
      (h.fac p).2.1)
    (fun p => le_up ((h.ae p.1 _).trans (mul_le_mul_of_nonneg_right (hp p) (zero_le_one.trans (h.h3 _ _)))) (n p)
      (h.fac p).2.2.1) K
  exact ⟨m, C, hC, fun i a b => k (i.1, i.2, a, b)⟩

theorem extae : UD (fun p : α × δ => wa p.1 * we p.2) wc wb fun p c b => X p.1 b c p.2 := fun K => by
  have a0 := fun a => zero_le_one.trans (h.a1 a)
  have hp : ∀ p : α × β × γ × δ, wa p.1 ≤ wa p.1 * we p.2.2.2 := fun p => le_mul_of_one_le_right (a0 _) (h.e1 _)
  have n : ∀ p : α × β × γ × δ, 0 ≤ wa p.1 * we p.2.2.2 := fun p => mul_nonneg (a0 _) (zero_le_one.trans (h.e1 _))
  obtain ⟨m, C, hC, k⟩ := h.dec.univ (w' := fun p => wa p.1 * we p.2.2.2) (t1 := fun p => wc p.2.2.1)
    (t2 := fun p => wb p.2.1) h.one (fun p => a0 _) (fun p => one_le_mul_of_one_le_of_one_le (h.a1 _) (h.e1 _))
    (fun p => zero_le_one.trans (h.c1 _)) (fun p => zero_le_one.trans (h.b1 _))
    (fun p => (hp p).trans (le_mul_of_one_le_right (n p) (h.one p)))
    (fun p => le_up ((h.ac p.1 _).trans (mul_le_mul_of_nonneg_right (hp p) (zero_le_one.trans (h.h2 _ _)))) (n p)
      (h.fac p).2.1)
    (fun p => le_up ((h.ab p.1 _).trans (mul_le_mul_of_nonneg_right (hp p) (zero_le_one.trans (h.h1 _ _)))) (n p)
      (h.fac p).1) K
  exact ⟨m, C, hC, fun i c b => k (i.1, b, c, i.2)⟩

theorem extce : UD (fun p : γ × δ => wc p.1 * we p.2) wa wb fun p a b => X a b p.1 p.2 := fun K => by
  have c0 := fun c => zero_le_one.trans (h.c1 c)
  have a0 := fun a => zero_le_one.trans (h.a1 a)
  have hp : ∀ p : α × β × γ × δ, wc p.2.2.1 ≤ wc p.2.2.1 * we p.2.2.2 := fun p =>
    le_mul_of_one_le_right (c0 _) (h.e1 _)
  have n : ∀ p : α × β × γ × δ, 0 ≤ wc p.2.2.1 * we p.2.2.2 := fun p =>
    mul_nonneg (c0 _) (zero_le_one.trans (h.e1 _))
  have b : ∀ p : α × β × γ × δ, wa p.1 ≤ wc p.2.2.1 * we p.2.2.2 * d2 p.1 p.2.2.1 := fun p =>
    (h.ca p.1 p.2.2.1).trans (mul_le_mul_of_nonneg_right (hp p) (zero_le_one.trans (h.h2 _ _)))
  obtain ⟨m, C, hC, k⟩ := h.dec.univ (w' := fun p => wc p.2.2.1 * we p.2.2.2) (t1 := fun p => wa p.1)
    (t2 := fun p => wb p.2.1) h.one (fun p => a0 _) (fun p => one_le_mul_of_one_le_of_one_le (h.c1 _) (h.e1 _))
    (fun p => a0 _) (fun p => zero_le_one.trans (h.b1 _)) (fun p => le_up (b p) (n p) (h.fac p).2.1)
    (fun p => le_up (b p) (n p) (h.fac p).2.1)
    (fun p => le_up2 (h.ab p.1 _) (b p) (zero_le_one.trans (h.h1 _ _)) (n p)
      (by rw [mul_comm]; exact (h.fac p).2.2.2)) K
  exact ⟨m, C, hC, fun i a b => k (a, b, i.1, i.2)⟩

end YMFlow.Lib.Ward.D4H

namespace YMFlow.Lib.Ward.Str

variable {F Gp : Type} {v : VD F Gp} {pF : F → Dir → ℝ} {pG : Gp → Dir → ℝ} (h : Str v pF pG)
include h

theorem K_ll : LL v.wF v.wF v.K := ll_of_dec h.K (fun _ _ => one_le_dd _ _) h.F1 h.F1 h.FF h.FF'

theorem D_ll : LL v.wF v.wG v.D := ll_of_dec h.D (fun _ _ => one_le_dd _ _) h.F1 h.G1 h.FG h.GF

theorem S3 : D3H v.wF v.wF v.wF v.S (fun a b => dd (pF a) (pF b)) fun a b => dd (pF a) (pF b) :=
  ⟨h.S, fun _ _ => one_le_dd _ _, fun _ _ => one_le_dd _ _, h.F1, h.F1, h.F1, h.FF, h.FF', h.FF, h.FF'⟩

theorem E3 : D3H v.wF v.wF v.wG v.D1 (fun a b => dd (pF a) (pF b)) fun a b => dd (pF a) (pG b) :=
  ⟨h.D1, fun _ _ => one_le_dd _ _, fun _ _ => one_le_dd _ _, h.F1, h.F1, h.G1, h.FF, h.FF', h.FG, h.GF⟩

theorem C3 : D3H v.wG v.wG v.wG v.CC (fun a b => dd (pG a) (pG b)) fun a b => dd (pG a) (pG b) :=
  ⟨h.CC, fun _ _ => one_le_dd _ _, fun _ _ => one_le_dd _ _, h.G1, h.G1, h.G1, h.GG',
    fun a b => by rw [dd_comm]; exact h.GG' b a, h.GG', fun a b => by rw [dd_comm]; exact h.GG' b a⟩

theorem V4' : D4H v.wF v.wF v.wF v.wF v.V4 (fun a b => dd (pF a) (pF b)) (fun a b => dd (pF a) (pF b))
    fun a b => dd (pF a) (pF b) :=
  ⟨h.V4, fun _ _ => one_le_dd _ _, fun _ _ => one_le_dd _ _, fun _ _ => one_le_dd _ _, h.F1, h.F1, h.F1, h.F1,
    h.FF, h.FF, h.FF', h.FF⟩

theorem E4 : D4H v.wF v.wF v.wF v.wG v.D2 (fun a b => dd (pF a) (pF b)) (fun a b => dd (pF a) (pF b))
    fun a b => dd (pF a) (pG b) :=
  ⟨h.D2, fun _ _ => one_le_dd _ _, fun _ _ => one_le_dd _ _, fun _ _ => one_le_dd _ _, h.F1, h.F1, h.F1, h.G1,
    h.FF, h.FF, h.FF', h.FG⟩

theorem S_ud : UD v.wF v.wF v.wF v.S := h.S3.exta

theorem E_ud : UD v.wF v.wF v.wG v.D1 := h.E3.exta

theorem H_ud : UD v.wF v.wF v.wG v.H := h.E3.extb

theorem B_ud : UD v.wG v.wF v.wF v.B := h.E3.extc

theorem CC_dd (hG : IsWt v.wG) (φ : Gp) : DD v.wG v.wG (v.CC φ) := h.C3.exta.dd hG φ

theorem V_ud : UD (fun p : F × F => v.wF p.1 * v.wF p.2) v.wF v.wF fun p => v.V4 p.1 p.2 := h.V4'.extab

theorem E2_ud : UD (fun p : F × F => v.wF p.1 * v.wF p.2) v.wF v.wG fun p => v.D2 p.1 p.2 := h.E4.extab

/-- `𝒟_{ib}(k,φ)` with the external labels `i, φ`. -/
theorem Bi_ud : UD (fun p : F × Gp => v.wF p.1 * v.wG p.2) v.wF v.wF fun p => v.Bi p.1 p.2 := h.E4.extae

/-- `𝒟_{ab}(k,φ)` with the external labels `k, φ`. -/
theorem DD2_ud : UD (fun p : F × Gp => v.wF p.1 * v.wG p.2) v.wF v.wF fun p => v.DD2 p.1 p.2 := h.E4.extce

theorem D1_dec : ∀ K : ℕ, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ a c ψ, n3 (v.D1 a c ψ) * (v.wF a ^ K * v.wG ψ ^ K) ≤ C * v.wF c ^ m := fun K => by
  obtain ⟨m, C, hC, k⟩ := h.H_ud K
  exact ⟨m, C, hC, fun a c ψ => k c a ψ⟩

theorem W2_gg : GG v.wF v.wF v.W2 := by
  obtain ⟨m, hm⟩ := h.W2
  obtain ⟨C, hC, k⟩ := hm 0
  refine ⟨m, C, hC, fun i j => ?_⟩
  have := k (i, j)
  simp only [pow_zero, mul_one] at this
  exact this.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
    (pow_nonneg (zero_le_one.trans (h.F1 i)) m) (one_le_pow₀ (h.F1 j))) hC)

theorem okb : v.Okb := ⟨h.S_ud, h.V_ud, h.E_ud, h.B_ud, h.H_ud, h.E2_ud, h.DD2_ud, h.W2_gg⟩

end YMFlow.Lib.Ward.Str

namespace YMFlow.Lib.Ward

/-- The estimate of a graph with two vertices at a bounded distance. -/
theorem core_sm {T : Type} {W D1 D2 : T → ℝ} (hW : IsWt W) {f V1 V2 : T → T3} {P : T → Prop} {A c : ℝ} {k : ℕ}
    (hA : 0 ≤ A) (hc : 1 ≤ c) (h1 : ∀ t, 1 ≤ D1 t) (h2 : ∀ t, 1 ≤ D2 t) (f0 : ∀ t, ¬P t → f t = 0)
    (hf : ∀ t, P t → n3 (f t) ≤ n3 (V1 t) * n3 (V2 t) * (A * W t ^ k))
    (hV1 : ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, n3 (V1 t) * D1 t ^ K ≤ C)
    (hV2 : ∃ m : ℕ, ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, P t → n3 (V2 t) * D2 t ^ K ≤ C * (c * (D1 t * D2 t)) ^ m)
    (hWb : ∀ t, P t → W t ≤ (c * (D1 t * D2 t) ^ 2) ^ 5) : Sm f := by
  obtain ⟨m, hm⟩ := hV2
  obtain ⟨C2, hC2, k2⟩ := hm (2 * (5 * (k + 6)) + m)
  obtain ⟨C1, hC1, k1⟩ := hV1 (2 * (5 * (k + 6)) + m)
  have hc0 : 0 ≤ c := by linarith
  refine (hW.sm_of (C := A * c ^ (5 * (k + 6)) * (C1 * (C2 * c ^ m))) fun t => ?_).1
  by_cases ht : P t
  · have d1 : 0 < D1 t := by linarith [h1 t]
    have d2 : 0 < D2 t := by linarith [h2 t]
    have w := hW.pos t
    have n1 := n3_nonneg (V1 t)
    have n2 := n3_nonneg (V2 t)
    have e1 : n3 (V2 t) * D2 t ^ (2 * (5 * (k + 6))) ≤ C2 * c ^ m * D1 t ^ m := by
      refine le_of_mul_le_mul_right ?_ (pow_pos d2 m)
      calc _ = n3 (V2 t) * D2 t ^ (2 * (5 * (k + 6)) + m) := by ring
        _ ≤ C2 * (c * (D1 t * D2 t)) ^ m := k2 t ht
        _ = _ := by ring
    have e2 : W t ^ (k + 6) ≤ c ^ (5 * (k + 6)) * (D1 t ^ (2 * (5 * (k + 6))) * D2 t ^ (2 * (5 * (k + 6)))) :=
      (pow_le_pow_left₀ w.le (hWb t ht) _).trans (le_of_eq (by ring))
    calc n3 (f t) * W t ^ 6 ≤ n3 (V1 t) * n3 (V2 t) * (A * W t ^ k) * W t ^ 6 :=
          mul_le_mul_of_nonneg_right (hf t ht) (by positivity)
      _ = A * (n3 (V1 t) * n3 (V2 t)) * W t ^ (k + 6) := by ring
      _ ≤ A * (n3 (V1 t) * n3 (V2 t)) *
          (c ^ (5 * (k + 6)) * (D1 t ^ (2 * (5 * (k + 6))) * D2 t ^ (2 * (5 * (k + 6))))) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = A * c ^ (5 * (k + 6)) * (n3 (V1 t) * D1 t ^ (2 * (5 * (k + 6))) *
          (n3 (V2 t) * D2 t ^ (2 * (5 * (k + 6))))) := by ring
      _ ≤ A * c ^ (5 * (k + 6)) * (n3 (V1 t) * D1 t ^ (2 * (5 * (k + 6))) * (C2 * c ^ m * D1 t ^ m)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 (by positivity)) (by positivity)
      _ = A * c ^ (5 * (k + 6)) * (n3 (V1 t) * D1 t ^ (2 * (5 * (k + 6)) + m) * (C2 * c ^ m)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (k1 t) (by positivity)) (by positivity)
  · rw [f0 t ht, n3_zero, zero_mul]
    positivity

/-- The bounds of the five weights of the cubic graph. -/
theorem five_le {c D1 D2 w0 w1 w2 w3 w4 : ℝ} (hc : 1 ≤ c) (h1 : 1 ≤ D1) (h2 : 1 ≤ D2) (p0 : 0 ≤ w0) (p1 : 0 ≤ w1)
    (p2 : 0 ≤ w2) (p3 : 0 ≤ w3) (p4 : 0 ≤ w4) (k0 : w0 ≤ c * D1) (k1 : w1 ≤ c * D1) (k2 : w2 ≤ c * (D1 * D2))
    (k3 : w3 ≤ w2 * D2) (k4 : w4 ≤ w2 * D2) :
    w0 * (w1 * (w2 * (w3 * w4))) ≤ (c * (D1 * D2) ^ 2) ^ 5 := by
  have hE : 1 ≤ D1 * D2 := one_le_mul_of_one_le_of_one_le h1 h2
  have a1 : D1 ≤ D1 * D2 := le_mul_of_one_le_right (by linarith) h2
  have a2 : D2 ≤ D1 * D2 := le_mul_of_one_le_left (by linarith) h1
  have a3 : D1 * D2 ≤ (D1 * D2) ^ 2 := by nlinarith
  have c0 : 0 ≤ c := by linarith
  set E := c * (D1 * D2) ^ 2 with hEd
  have e : c * (D1 * D2) ≤ E := mul_le_mul_of_nonneg_left a3 c0
  have b0 : w0 ≤ E := k0.trans ((mul_le_mul_of_nonneg_left a1 c0).trans e)
  have b1 : w1 ≤ E := k1.trans ((mul_le_mul_of_nonneg_left a1 c0).trans e)
  have b2 : w2 ≤ E := k2.trans e
  have q : w2 * D2 ≤ E := by
    calc w2 * D2 ≤ c * (D1 * D2) * (D1 * D2) :=
          mul_le_mul k2 a2 (by linarith) (by positivity)
      _ = E := by rw [hEd]; ring
  have b3 : w3 ≤ E := k3.trans q
  have b4 : w4 ≤ E := k4.trans q
  have hE0 : 0 ≤ E := p0.trans b0
  calc w0 * (w1 * (w2 * (w3 * w4))) ≤ E * (E * (E * (E * E))) :=
        mul_le_mul b0 (mul_le_mul b1 (mul_le_mul b2 (mul_le_mul b3 b4 p4 hE0) (by positivity) hE0) (by positivity) hE0)
          (by positivity) hE0
    _ = E ^ 5 := by ring

/-- The distance of a label from the centre of a vertex. -/
theorem dd_centre (x y z : Dir → ℝ) : dd x ((1 / 3 : ℝ) • (x + y + z)) ≤ dd x y * dd x z := by
  have e : x - (1 / 3 : ℝ) • (x + y + z) = (1 / 3 : ℝ) • ((x - y) + (x - z)) := by
    funext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have h1 : enorm4 ((1 / 3 : ℝ) • ((x - y) + (x - z))) = 1 / 3 * enorm4 ((x - y) + (x - z)) := by
    simp only [YMFlow.Lib.Taylor.enorm4_eq_norm, WithLp.toLp_smul, norm_smul]; norm_num
  have h2 := YMFlow.Lib.Taylor.enorm4_add_le (x - y) (x - z)
  have a := YMFlow.Lib.Misc.enorm4_nonneg (x - y)
  have b := YMFlow.Lib.Misc.enorm4_nonneg (x - z)
  unfold dd
  rw [e, h1]
  nlinarith [mul_nonneg a b]

end YMFlow.Lib.Ward

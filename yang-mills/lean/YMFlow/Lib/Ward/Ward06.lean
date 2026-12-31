module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor31
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Ward.Ward02
public import YMFlow.Lib.Ward.Ward03
public import YMFlow.Lib.Ward.Ward04
public import YMFlow.Lib.Ward.Ward05

/-!
# YMFlow.Lib.Ward.Ward06

Library subject `Ward`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.DT`
- `YMFlow.M3.Proofs.Ward.EVar`
- `YMFlow.M3.Proofs.Ward.HaarL`
- `YMFlow.M3.Proofs.Ward.EVar2`
- `YMFlow.M3.Proofs.Ward.HaarD`
- `YMFlow.M3.Proofs.Ward.StatN`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

/-- The transported slice point `(t, Υ_t(x,y) Σ_i y_i w_i)`. -/
def YT (X : Lie N) (x y : Dir → ℝ) {m : ℕ} (w : Fin m → Lie N) (q : ℝ × (Fin m → ℝ)) : ℝ × Lie N :=
  (q.1, matAct (Upsilon X q.1 x y) (∑ i, q.2 i • w i))

theorem contDiff_YT (X : Lie N) (x y : Dir → ℝ) {m : ℕ} (w : Fin m → Lie N) {n : WithTop ℕ∞} :
    ContDiff ℝ n (YT X x y w) := by
  have h1 : ContDiff ℝ n (fun q : ℝ × (Fin m → ℝ) => ∑ i, q.2 i • w i) :=
    ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).comp contDiff_snd).smul contDiff_const
  have h2 : ContDiff ℝ n (fun q : ℝ × (Fin m → ℝ) => (q.1, ∑ i, q.2 i • w i)) := contDiff_fst.prodMk h1
  have h3 := (contDiff_matAct_Upsilon X x y (n := n)).comp h2
  exact contDiff_fst.prodMk h3

theorem YT_zero (X : Lie N) (x y : Dir → ℝ) {m : ℕ} (w : Fin m → Lie N) : YT X x y w (0, 0) = 0 := by
  simp only [YT, Pi.zero_apply, zero_smul, Finset.sum_const_zero, YMFlow.Lib.Misc.matAct_zero]
  rfl

/-- The entry of `𝒟(A)φ` along the slice, as a function of `(t, y)`. -/
def GdT (X : Lie N) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (γ : LieIdx N) {m : ℕ} (w : Fin m → Lie N)
    (q : ℝ × (Fin m → ℝ)) : ℝ :=
  inner ℝ (lieBasis N γ) (matAct (Upsilon X q.1 (midpt k) (ptR k.1))
    (DYt X x Z k (YT X (ptR k.1) (midpt k) w q)))

theorem contDiffAt_GdT (X : Lie N) (x : Pt ℤ) (Z : Lie N) (k : Link ℤ) (γ : LieIdx N) {m : ℕ}
    (w : Fin m → Lie N) (n : ℕ) : ContDiffAt ℝ n (GdT X x Z k γ w) (0, 0) := by
  unfold GdT
  have h2 : ContDiffAt ℝ n (DYt X x Z k ∘ YT X (ptR k.1) (midpt k) w) (0, 0) := by
    refine ContDiffAt.comp (0, 0) ?_ (contDiff_YT X _ _ w).contDiffAt
    rw [YT_zero]
    exact contDiffAt_DYt X x Z k n
  have h3 := (contDiff_matAct_Upsilon X (midpt k) (ptR k.1) (n := n)).contDiffAt.comp
    (x := ((0 : ℝ), (0 : Fin m → ℝ))) (contDiffAt_fst.prodMk h2)
  exact contDiffAt_const.inner ℝ h3

theorem dF_eq_GdT (X : Lie N) (l : List (Link ℤ × Lie N)) (k : FLab N) (φ : GLab N) (t : ℝ) :
    YMFlow.Lib.Taylor.dF X l k φ t = iteratedFDeriv ℝ l.length
      (fun y => GdT X φ.1 (lieBasis N φ.2) k.1 k.2 (fun i => YMFlow.Lib.Taylor.fieldsL l i k.1) (t, y)) 0 (YMFlow.Lib.Misc.ev _) := by
  have h : YMFlow.Lib.Taylor.sliceX (fun A => inner ℝ (lieBasis N k.2) (transDA X t A (Pi.single φ.1 (lieBasis N φ.2)) k.1)) 0
      (YMFlow.Lib.Taylor.fieldsL l) = fun y => GdT X φ.1 (lieBasis N φ.2) k.1 k.2 (fun i => YMFlow.Lib.Taylor.fieldsL l i k.1) (t, y) := by
    funext y
    have hA : (0 + ∑ i, y i • YMFlow.Lib.Taylor.fieldsL l i : Field ℤ (Lie N)) k.1 = ∑ i, y i • YMFlow.Lib.Taylor.fieldsL l i k.1 := by
      simp [Finset.sum_apply]
    show inner ℝ _ (transDA X t (0 + ∑ i, y i • YMFlow.Lib.Taylor.fieldsL l i) _ k.1) = _
    rw [transDA_eq_DYt]
    simp only [YMFlow.Lib.Taylor.trA, hA]
    rfl
  show iteratedFDeriv ℝ l.length (YMFlow.Lib.Taylor.sliceX _ 0 (YMFlow.Lib.Taylor.fieldsL l)) 0 (YMFlow.Lib.Misc.ev _) = _
  rw [h]

/-- **The entries of `𝒟'_φ` along a list are smooth in `t` at `0`.** -/
theorem contDiffAt_dF (X : Lie N) (l : List (Link ℤ × Lie N)) (k : FLab N) (φ : GLab N) (n : ℕ) :
    ContDiffAt ℝ n (YMFlow.Lib.Taylor.dF X l k φ) 0 := by
  have hfun : YMFlow.Lib.Taylor.dF X l k φ = fun t => iteratedFDeriv ℝ l.length
      (fun y => GdT X φ.1 (lieBasis N φ.2) k.1 k.2 (fun i => YMFlow.Lib.Taylor.fieldsL l i k.1) (t, y)) 0 (YMFlow.Lib.Misc.ev _) := by
    funext t
    exact dF_eq_GdT X l k φ t
  rw [hfun]
  exact contDiffAt_iter_partial (contDiffAt_GdT X _ _ _ _ _) _ n _

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.VD.IsP

variable {F Gp : Type} {v : VD F Gp} {G : F → F → T3} {Nk : Gp → F → T3}

/-- `Σ` is symmetric. -/
theorem Sig_symm (h : v.Ok) (hp : v.IsP G Nk) (i j : F) : v.Sig G Nk i j = v.Sig G Nk j i := by
  have hF := h.hF
  have hG := h.hG
  have e4 : v.V4 i j = v.V4 j i := by funext a b; exact h.V_symm' i j a b
  have e2 : v.D2 i j = v.D2 j i := by funext a b; exact h.D2_symm i j a b
  unfold Sig
  rw [h.W2_symm i j, e4, e2, cyc4 hF hF hF hF hp.G_gg (h.S_dd i) hp.G_gg (h.S_dd j),
    cyc4 hG hF hG hF hp.N_gg (h.E_dd i) hp.N_gg (h.E_dd j)]

end YMFlow.Lib.Ward.VD.IsP

namespace YMFlow.Lib.Ward.VD

variable {F Gp : Type} {v : VD F Gp} {G : F → F → T3} {Nk : Gp → F → T3}

/-- `(𝔯_𝔭φ)_i`. -/
def Rp (v : VD F Gp) (G : F → F → T3) (Nk : Gp → F → T3) (i : F) (φ : Gp) : T3 :=
  ∑ k ∈ v.supp φ, v.P G Nk k * v.D1 i k φ

end YMFlow.Lib.Ward.VD

namespace YMFlow.Lib.Ward.VD.IsP

variable {F Gp : Type} {v : VD F Gp} {G : F → F → T3} {Nk : Gp → F → T3}

/-- `Σ𝒟 = 𝒦𝒴 - 𝔯_𝔭` as matrices. -/
theorem SigD (h : v.Ok) (hp : v.IsP G Nk) :
    mm (v.Sig G Nk) v.D = fun i φ => mm v.K (v.Y G Nk) i φ - v.Rp G Nk i φ := by
  funext i φ
  rw [h.mm_supp _ v.D h.D_supp]
  exact hp.ward2 h i φ

theorem P_vg (h : v.Ok) (hb : v.Okb) (hp : v.IsP G Nk) (hW : Vg v.wF v.W1) : Vg v.wF (v.P G Nk) := by
  obtain ⟨m1, C1, c1, h1⟩ := hW
  obtain ⟨m2, C2, c2, h2⟩ := hb.S_ud.L_le h.hF h.hF h.hF hp.G_gg
  obtain ⟨m3, C3, c3, h3⟩ := hb.E_ud.L_le h.hF h.hG h.hF hp.N_gg
  refine ⟨m1 + m2 + m3, C1 + C2 + C3, by positivity, fun i => ?_⟩
  have k1 : v.wF i ^ m1 ≤ v.wF i ^ (m1 + m2 + m3) := h.hF.pow_le i (by omega)
  have k2 : v.wF i ^ m2 ≤ v.wF i ^ (m1 + m2 + m3) := h.hF.pow_le i (by omega)
  have k3 : v.wF i ^ m3 ≤ v.wF i ^ (m1 + m2 + m3) := h.hF.pow_le i (by omega)
  have q2 : n3 ((1 / 2 : ℝ) • L G (v.S i)) ≤ n3 (L G (v.S i)) := by
    rw [n3_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [n3_nonneg (L G (v.S i))]
  calc n3 (v.P G Nk i) ≤ n3 (v.W1 i) + n3 (L G (v.S i)) + n3 (L Nk (v.D1 i)) :=
        (n3_sub_le _ _).trans (add_le_add_left ((n3_add_le _ _).trans (add_le_add_right q2 _)) _)
    _ ≤ C1 * v.wF i ^ m1 + C2 * v.wF i ^ m2 + C3 * v.wF i ^ m3 := add_le_add (add_le_add (h1 i) (h2 i)) (h3 i)
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left k1 c1
        have := mul_le_mul_of_nonneg_left k2 c2
        have := mul_le_mul_of_nonneg_left k3 c3
        linarith

end YMFlow.Lib.Ward.VD.IsP

namespace YMFlow.Lib.Ward.VD

variable {F Gp : Type} {v : VD F Gp} {G : F → F → T3} {Nk : Gp → F → T3}

/-- `Rp` as a sum over all labels. -/
theorem Rp_eq (h : v.Ok) (i : F) (φ : Gp) : v.Rp G Nk i φ = ∑' k, v.P G Nk k * v.D1 i k φ :=
  (tsum_eq_sum fun k hk => by rw [h.D1_supp φ i k hk, mul_zero]).symm

end YMFlow.Lib.Ward.VD

namespace YMFlow.Lib.Ward.VD.IsP

variable {F Gp : Type} {v : VD F Gp} {G : F → F → T3} {Nk : Gp → F → T3}

/-- `Σ_φ (𝔯_𝔭)_{iφ}ℳ_{φi} = Σ_k 𝔭_k Σ_φ 𝒟_i(k,φ)ℳ_{φi}`, with the absolute convergence. -/
theorem RpM (h : v.Ok) (hb : v.Okb) (hp : v.IsP G Nk) (hW : Vg v.wF v.W1) {M : Gp → F → T3}
    (hM : GG v.wG v.wF M) (i : F) :
    (Sm fun p : F × Gp => v.P G Nk p.1 * (v.D1 i p.1 p.2 * M p.2 i)) ∧ (Sm fun φ => v.Rp G Nk i φ * M φ i) ∧
      ∑' φ, v.Rp G Nk i φ * M φ i = ∑' k, v.P G Nk k * mm (v.D1 i) M k i := by
  have t := trip_gdg h.hF h.hG (hp.P_vg h hb hW) (h.E_dd i) (hM.col h.hF i)
  have s : Sm fun p : F × Gp => v.P G Nk p.1 * v.D1 i p.1 p.2 * M p.2 i := t.2.2
  have e : (fun φ => v.Rp G Nk i φ * M φ i) = fun φ => ∑' k, v.P G Nk k * v.D1 i k φ * M φ i := by
    funext φ
    rw [Rp_eq h, ← Summable.tsum_mul_right _ (t.1 φ).summable]
  have a := t.assoc
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_assoc] using s
  · rw [e]; exact s.iter'
  · refine Eq.trans ?_ a
    exact tsum_congr fun φ => by rw [Rp_eq h]

end YMFlow.Lib.Ward.VD.IsP

namespace YMFlow.Lib.Ward

variable {A Fs Gs I : Type} [Fintype I] {C C0 D D0 : Type} [Fintype C] [Fintype C0] [Fintype D] [Fintype D0]
  [AddCommGroup A] {sh : A → Fs → Fs} {sg : A → Gs → Gs} {cell : C → Fs × I} {c0 : C0 → Fs} {e : C ≃ C0 × I}
  {gcell : D → Gs × I} {d0 : D0 → Gs} {e' : D ≃ D0 × I}

theorem tsum_col {f : Gs × I → T3} (h : Sm f) : (Sm fun s => ∑ b, f (s, b)) ∧ ∑' q, f q = ∑' s, ∑ b, f (s, b) := by
  have h1 := h.iter
  simp only [tsum_fintype] at h1
  refine ⟨h1, ?_⟩
  rw [h.tsum_prod]
  simp only [tsum_fintype]

theorem cell_sum (hc : IsCell C0 sh cell c0 e) (f : Fs × I → T3) : ∑ c, f (cell c) = ∑ c, ∑ a, f (c0 c, a) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun c => by rw [hc.cell_eq]

/-- **Exchange of the cell label.** -/
theorem lab_swap (hc : IsCell C0 sh cell c0 e) (hd : IsCell D0 sg gcell d0 e') (hsh : ∀ u s, sh (-u) (sh u s) = s)
    (hsg : ∀ u s, sg (-u) (sg u s) = s) {f : Fs × I → Gs × I → T3}
    (hf : ∀ u s s', ∑ a, ∑ b, f (sh u s, a) (sg u s', b) = ∑ a, ∑ b, f (s, a) (s', b)) (h1 : ∀ p, Sm (f p))
    (h2 : ∀ q, Sm fun p => f p q) : ∑ c, ∑' q, f (cell c) q = ∑ d, ∑' p, f p (gcell d) := by
  have g1 : ∀ s, Sm fun s' => ∑ a, ∑ b, f (s, a) (s', b) := fun s =>
    Sm.finset_sum _ fun a _ => (tsum_col (h1 (s, a))).1
  have g2 : ∀ s', Sm fun s => ∑ a, ∑ b, f (s, a) (s', b) := fun s' => by
    have : (fun s => ∑ a, ∑ b, f (s, a) (s', b)) = fun s => ∑ b, ∑ a, f (s, a) (s', b) :=
      funext fun s => Finset.sum_comm
    rw [this]
    exact Sm.finset_sum _ fun b _ => (tsum_col (h2 (s', b))).1
  have k := cell_swap hc.bij hd.bij hsh hsg (g := fun s s' => ∑ a, ∑ b, f (s, a) (s', b)) hf g1 g2
  rw [cell_sum hc fun p => ∑' q, f p q, cell_sum hd fun q => ∑' p, f p q]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (k.trans (Finset.sum_congr rfl fun d _ => ?_))
  · simp only [fun a => (tsum_col (h1 (c0 c, a))).2]
    exact (Sm.tsum_fin fun a => (tsum_col (h1 (c0 c, a))).1).symm
  · simp only [fun b => (tsum_col (h2 (d0 d, b))).2]
    rw [← Sm.tsum_fin fun b => (tsum_col (h2 (d0 d, b))).1]
    exact tsum_congr fun s => Finset.sum_comm

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.VD

variable {A Fs Gs I : Type} [Fintype I] [DecidableEq I] [AddCommGroup A]

/-- The covariance of the vertices under a group of translations. -/
structure Geo (v : VD (Fs × I) (Gs × I)) (sh : A → Fs → Fs) (R : A → Fs → Matrix I I T3) (sg : A → Gs → Gs)
    (R' : A → Gs → Matrix I I T3) : Prop where
  sh_neg : ∀ u s, sh (-u) (sh u s) = s
  sg_neg : ∀ u s, sg (-u) (sg u s) = s
  hl : ∀ u s, (R u s).transpose * R u s = 1
  hl' : ∀ u s, (R' u s).transpose * R' u s = 1
  cov : ∀ u, v.Cov (Um (sh u) (R u)) (Us (sh u)) (Um (sg u) (R' u)) (Us (sg u))

end YMFlow.Lib.Ward.VD

namespace YMFlow.Lib.Ward.VD.Geo

variable {A Fs Gs I : Type} [Fintype I] [DecidableEq I] [AddCommGroup A]
variable {v : VD (Fs × I) (Gs × I)} {G : Fs × I → Fs × I → T3} {Nk : Gs × I → Fs × I → T3} {sh : A → Fs → Fs}
  {R : A → Fs → Matrix I I T3} {sg : A → Gs → Gs} {R' : A → Gs → Matrix I I T3}

theorem sh_inj (g : v.Geo sh R sg R') (u : A) : Function.Injective (sh u) :=
  Function.LeftInverse.injective (g.sh_neg u)

theorem sg_inj (g : v.Geo sh R sg R') (u : A) : Function.Injective (sg u) :=
  Function.LeftInverse.injective (g.sg_neg u)

/-- The density of `𝔭_k Σ_φ 𝒟_i(k,φ)ℳ_{φi}` is invariant. -/
theorem dens_P (h : v.Ok) (g : v.Geo sh R sg R') (hp : v.IsP G Nk)
    (hcp : ∀ u, CovP (Um (sh u) (R u)) (Um (sg u) (R' u)) G Nk) {M : Gs × I → Fs × I → T3} (hM : GG v.wG v.wF M)
    (hMi : ∀ u, Itw (Um (sg u) (R' u)) (Um (sh u) (R u)) M M) (u : A) (s s' : Fs) :
    ∑ a, ∑ b, v.P G Nk (sh u s', b) * mm (v.D1 (sh u s, a)) M (sh u s', b) (sh u s, a) =
      ∑ a, ∑ b, v.P G Nk (s', b) * mm (v.D1 (s, a)) M (s', b) (s, a) := by
  have hF := h.hF
  have hG := h.hG
  have hc := g.cov u
  -- the colour trace of `T_k = H_kℳ` at the site `s`
  let q : Fs → Fs × I → T3 := fun s k => ∑ a, mm (v.H k) M (s, a) (s, a)
  have P1 : ∀ b, ∑ b', R u s' b' b * v.P G Nk (sh u s', b') = v.P G Nk (s', b) := fun b => by
    have := hc.P_inv h hp (hcp u) (s', b)
    rw [act_Um] at this
    exact this
  have hr := mul_eq_one_comm.1 (g.hl u s)
  have hr' := mul_eq_one_comm.1 (g.hl u s')
  have hHi := cc_dd (U := Um (sh u) (R u)) (su := Us (sh u)) hF hG h.H_dd
  have q1 : ∀ b, ∑ b', R u s' b' b * q (sh u s) (sh u s', b') = q s (s', b) := fun b => by
    have c1 : Itw (Um (sh u) (R u)) (Um (sh u) (R u)) (mm (cc (Um (sh u) (R u)) (Us (sh u)) v.H (s', b)) M)
        (mm (v.H (s', b)) M) :=
      Itw.comp1 hF hG hF hc.hU hc.hV hc.hU ((hHi _).ll hF hG) ((h.H_dd _).ll hF hG) hM hM (hc.H _) (hMi u)
    have e1 := c1.blk (g.sh_inj u) s s
    have e2 : (blk (mm (cc (Um (sh u) (R u)) (Us (sh u)) v.H (s', b)) M) (sh u s) (sh u s)).trace =
        (blk (mm (v.H (s', b)) M) s s).trace := by
      have e3 : blk (mm (cc (Um (sh u) (R u)) (Us (sh u)) v.H (s', b)) M) (sh u s) (sh u s) =
          R u s * blk (mm (v.H (s', b)) M) s s * (R u s).transpose := by
        rw [← e1, Matrix.mul_assoc, hr, Matrix.mul_one]
      rw [e3, Matrix.trace_mul_comm, ← Matrix.mul_assoc, g.hl, Matrix.one_mul]
    refine Eq.trans ?_ e2
    have e4 := mm_cc_left (U := Um (sh u) (R u)) (su := Us (sh u)) M (X := v.H)
      (fun i a c => sm_vd_vg hG ((h.H_dd i).row hF a) (hM.col hF c)) (s', b)
    rw [e4]
    show _ = ∑ a, act (Um (sh u) (R u)) (Us (sh u)) (fun k => mm (v.H k) M (sh u s, a) (sh u s, a)) (s', b)
    simp only [act_Um]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b' _ => Finset.mul_sum _ _ _
  have P2 : ∀ b', v.P G Nk (sh u s', b') = ∑ b, R u s' b' b * v.P G Nk (s', b) := fun b' => by
    simp only [← P1, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have : ∀ c, ∑ b, R u s' b' b * R u s' c b * v.P G Nk (sh u s', c) =
        (if b' = c then 1 else 0) * v.P G Nk (sh u s', c) := fun c => by
      rw [← Finset.sum_mul]
      have e := congrFun (congrFun hr' b') c
      rw [Matrix.mul_apply, Matrix.one_apply] at e
      rw [← e]; rfl
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have fin : ∀ s s', ∑ a, ∑ b, v.P G Nk (s', b) * mm (v.D1 (s, a)) M (s', b) (s, a) =
      ∑ b, v.P G Nk (s', b) * q s (s', b) := fun s s' => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  rw [fin, fin]
  simp only [P2, Finset.sum_mul, ← q1, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring

end YMFlow.Lib.Ward.VD.Geo

namespace YMFlow.Lib.Ward

open MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Matrix.Norms.Frobenius ContDiff
open YMFlow
variable {N : ℕ}

/-- Haar measure is right invariant. -/
theorem haarSU_isMulRightInvariant : (haarSU N).IsMulRightInvariant := by
  haveI := isProbabilityMeasure_haarSU N
  haveI : (haarSU N).IsHaarMeasure := by unfold haarSU; infer_instance
  refine ⟨fun g => ?_⟩
  set ν := Measure.map (· * g) (haarSU N)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  have h := isMulInvariant_eq_smul_of_compactSpace ν (haarSU N)
  have hu := congrArg (fun m : Measure (SU N) => m Set.univ) h
  simp only [Measure.smul_apply, measure_univ] at hu
  rw [ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  have hc : ν.haarScalarFactor (haarSU N) = 1 := by exact_mod_cast hu.symm
  rw [h, hc, one_smul]

/-- `V ↦ gVh` preserves Haar measure. -/
theorem measurePreserving_mulmul (g h : SU N) : MeasurePreserving (fun V : SU N => g * V * h) (haarSU N) (haarSU N) := by
  haveI : (haarSU N).IsHaarMeasure := by unfold haarSU; infer_instance
  haveI := haarSU_isMulRightInvariant (N := N)
  exact (measurePreserving_mul_right (haarSU N) h).comp (measurePreserving_mul_left (haarSU N) g)

open Classical in
/-- A function in the chart as a function on the group, `0` outside the image. -/
def gF (H : HaarChart N) (g : Lie N → ℝ) : SU N → ℝ :=
  (expSU '' Metric.ball (0 : Lie N) H.r).piecewise (fun V => g (H.inv (V : YMFlow.Lib.SUChart.Mat N))) fun _ => 0

open Classical in
theorem gF_exp (H : HaarChart N) (g : Lie N → ℝ) {X : Lie N} (hX : X ∈ Metric.ball (0 : Lie N) H.r) :
    gF H g (expSU X) = g X := by
  unfold gF
  rw [Set.piecewise_eq_of_mem _ _ _ (Set.mem_image_of_mem _ hX)]
  exact congrArg g (H.inv_left X hX)

open Classical in
theorem gF_off (H : HaarChart N) (g : Lie N → ℝ) {V : SU N} (hV : V ∉ expSU '' Metric.ball (0 : Lie N) H.r) :
    gF H g V = 0 := Set.piecewise_eq_of_notMem _ _ _ hV

theorem integrable_gF (H : HaarChart N) {g : Lie N → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) :
    Integrable (gF H g) (haarSU N) := by
  haveI := isProbabilityMeasure_haarSU N
  have hcont : ContinuousOn (fun V : SU N => g (H.inv (V : YMFlow.Lib.SUChart.Mat N))) (expSU '' Metric.ball (0 : Lie N) H.r) := by
    rintro V ⟨X, hX, rfl⟩
    exact (hg.continuousAt.comp ((H.inv_smooth X hX).continuousAt.comp
      continuous_subtype_val.continuousAt)).continuousWithinAt
  have hmeas : Measurable (gF H g) := by
    classical
    unfold gF
    convert hcont.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) H.image_open.measurableSet
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgs
  refine Integrable.of_bound hmeas.aestronglyMeasurable C (Eventually.of_forall fun V => ?_)
  by_cases hV : V ∈ expSU '' Metric.ball (0 : Lie N) H.r
  · obtain ⟨X, hX, rfl⟩ := hV
    rw [gF_exp H g hX]; exact hC X
  · rw [gF_off H g hV, norm_zero]; exact le_trans (norm_nonneg _) (hC 0)

/-- **The transport of a test function.** -/
theorem setIntegral_transport (H : HaarChart N) {g : Lie N → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g)
    {φ : SU N → SU N} (hφ : MeasurePreserving φ (haarSU N) (haarSU N))
    (h0 : ∀ V, V ∉ expSU '' Metric.ball (0 : Lie N) H.r → gF H g (φ V) = 0) :
    ∫ X in Metric.ball (0 : Lie N) H.r, gF H g (φ (expSU X)) * H.J X =
      ∫ X in Metric.ball (0 : Lie N) H.r, g X * H.J X := by
  have hi := integrable_gF H hg hgs
  have e1 := H.changeVariables _ hi fun V hV => gF_off H g hV
  have e2 := H.changeVariables _ (hφ.integrable_comp_of_integrable hi) h0
  have e3 : ∫ V, gF H g (φ V) ∂(haarSU N) = ∫ V, gF H g V ∂(haarSU N) := by
    have := integral_map (μ := haarSU N) hφ.measurable.aemeasurable (f := gF H g)
      (by rw [hφ.map_eq]; exact hi.aestronglyMeasurable)
    rw [hφ.map_eq] at this
    exact this.symm
  have e4 : ∫ X in Metric.ball (0 : Lie N) H.r, gF H g (expSU X) * H.J X =
      ∫ X in Metric.ball (0 : Lie N) H.r, g X * H.J X :=
    setIntegral_congr_fun measurableSet_ball fun X hX => by simp only [gF_exp H g hX]
  simp only [Function.comp_apply] at e2
  rw [← e2, e3, e1, e4]

/-- A function which is continuous on an open set and orthogonal to all test functions vanishes there. -/
theorem zero_of_weak {U : Set (Lie N)} (hU : IsOpen U) {f : Lie N → ℝ} (hf : ContinuousOn f U)
    (h : ∀ g : Lie N → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U → ∫ x, g x * f x = 0) :
    ∀ x ∈ U, f x = 0 := by
  have hae : ∀ᵐ x ∂(volume : Measure (Lie N)), x ∈ U → f x = 0 :=
    hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrableOn (μ := volume) hU.measurableSet)
      fun g hg hgs hsub => h g hg hgs hsub
  intro X hX
  by_contra hne
  have hopen : IsOpen (U ∩ f ⁻¹' {0}ᶜ) := hf.isOpen_inter_preimage hU isOpen_compl_singleton
  have hpos : 0 < volume (U ∩ f ⁻¹' {0}ᶜ) := IsOpen.measure_pos (volume : Measure (Lie N)) hopen ⟨X, hX, hne⟩
  have hzero : volume (U ∩ f ⁻¹' {0}ᶜ) = 0 := by
    rw [ae_iff] at hae
    refine le_antisymm (le_trans (measure_mono ?_) hae.le) bot_le
    rintro x ⟨hx1, hx2⟩
    exact fun h' => hx2 (h' hx1)
  exact absurd hzero hpos.ne'

/-- `Ad(g)` as an isometry. -/
def adIso (g : SU N) : Lie N ≃ₗᵢ[ℝ] Lie N where
  toFun := adSU g
  invFun := adSU g⁻¹
  left_inv Y := by rw [← YMFlow.Lib.SUChart.adSU_mul, inv_mul_cancel, YMFlow.Lib.SUChart.adSU_one]
  right_inv Y := by rw [← YMFlow.Lib.SUChart.adSU_mul, mul_inv_cancel, YMFlow.Lib.SUChart.adSU_one]
  map_add' := YMFlow.Lib.SUChart.adSU_add g
  map_smul' := YMFlow.Lib.SUChart.adSU_smul g
  norm_map' Y := by
    have h := YMFlow.Lib.SUChart.ad_inner g Y Y
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem adIso_apply (g : SU N) (Y : Lie N) : adIso g Y = adSU g Y := rfl

theorem adSU_mem_ball {H : HaarChart N} (g : SU N) {X : Lie N} :
    adSU g X ∈ Metric.ball (0 : Lie N) H.r ↔ X ∈ Metric.ball (0 : Lie N) H.r := by
  rw [mem_ball_zero_iff, mem_ball_zero_iff, YMFlow.Lib.SUChart.norm_adSU]

/-- **`J(Ad(g)A) = J(A)` on the ball.** -/
theorem J_ad (H : HaarChart N) (g₀ : SU N) {X : Lie N} (hX : X ∈ Metric.ball (0 : Lie N) H.r) :
    H.J (adSU g₀ X) = H.J X := by
  set B := Metric.ball (0 : Lie N) H.r
  have hB : IsOpen B := Metric.isOpen_ball
  have hca : Continuous (adSU g₀ : Lie N → Lie N) := (adIso g₀).continuous
  have hc2 : ContinuousOn (fun X => H.J (adSU g₀ X)) B :=
    (continuousOn_J H).comp hca.continuousOn fun X hX => (adSU_mem_ball g₀).2 hX
  refine sub_eq_zero.1 (zero_of_weak hB (f := fun X => H.J (adSU g₀ X) - H.J X) (hc2.sub (continuousOn_J H)) ?_ X hX)
  intro g hg hgs hsub
  have c1 := continuous_mul_of_tsupport hB hg.continuous hsub hc2
  have c2 := continuous_mul_of_tsupport hB hg.continuous hsub (continuousOn_J H)
  have i1 := c1.integrable_of_hasCompactSupport (μ := volume) (hgs.mul_right (f' := fun X => H.J (adSU g₀ X)))
  have i2 := c2.integrable_of_hasCompactSupport (μ := volume) (hgs.mul_right (f' := H.J))
  have hz : ∀ f : Lie N → ℝ, ∀ x ∉ B, g x * f x = 0 := fun f x hx => by
    have : x ∉ tsupport g := fun h' => hx (hsub h')
    rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
  simp only [mul_sub]
  rw [integral_sub i1 i2, ← setIntegral_eq_integral_of_forall_compl_eq_zero (hz _),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hz H.J)]
  -- the conjugation by `g₀⁻¹` on the group
  have t := setIntegral_transport H hg.continuous hgs (measurePreserving_mulmul g₀⁻¹ g₀) fun V hV => by
    refine gF_off H g fun hV' => hV ?_
    obtain ⟨Y, hY, e⟩ := hV'
    refine ⟨adSU g₀ Y, (adSU_mem_ball g₀).2 hY, ?_⟩
    rw [YMFlow.Lib.SUChart.expSU_adSU, e]; group
  have t2 : ∫ X in B, gF H g (g₀⁻¹ * expSU X * g₀) * H.J X = ∫ X in B, g (adSU g₀⁻¹ X) * H.J X :=
    setIntegral_congr_fun measurableSet_ball fun X hX => by
      have e : g₀⁻¹ * expSU X * g₀ = expSU (adSU g₀⁻¹ X) := by rw [YMFlow.Lib.SUChart.expSU_adSU, inv_inv]
      simp only [e, gF_exp H g ((adSU_mem_ball g₀⁻¹).2 hX)]
  have t3 : ∫ X in B, g X * H.J (adSU g₀ X) = ∫ X in B, g (adSU g₀⁻¹ X) * H.J X := by
    have k := (adIso g₀).measurePreserving.integral_comp' (f := (adIso g₀).toHomeomorph.toMeasurableEquiv)
      (B.indicator fun X => g (adSU g₀⁻¹ X) * H.J X)
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball, ← k]
    congr 1
    funext X
    show _ = B.indicator (fun X => g (adSU g₀⁻¹ X) * H.J X) (adSU g₀ X)
    by_cases hX : X ∈ B
    · rw [Set.indicator_of_mem hX, Set.indicator_of_mem ((adSU_mem_ball g₀).2 hX), ← YMFlow.Lib.SUChart.adSU_mul, inv_mul_cancel, YMFlow.Lib.SUChart.adSU_one]
    · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem fun h => hX ((adSU_mem_ball g₀).1 h)]
  rw [t3, ← t2, t, sub_self]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.VD.IsP

variable {A Fs Gs I : Type} [Fintype I] [DecidableEq I] [AddCommGroup A] {C C0 D D0 : Type} [Fintype C]
  [Fintype C0] [Fintype D] [Fintype D0] {v : VD (Fs × I) (Gs × I)} {G : Fs × I → Fs × I → T3}
  {Nk : Gs × I → Fs × I → T3} {sh : A → Fs → Fs} {R : A → Fs → Matrix I I T3} {sg : A → Gs → Gs}
  {R' : A → Gs → Matrix I I T3} {cell : C → Fs × I} {c0 : C0 → Fs} {e : C ≃ C0 × I} {gcell : D → Gs × I}
  {d0 : D0 → Gs} {e' : D ≃ D0 × I} {M : Gs × I → Fs × I → T3}

omit [Fintype I] [DecidableEq I] in
/-- `Tr_cell(ΣDℳ)`, with the Ward identity. -/
theorem sig_DM (h : v.Ok) (hb : v.Okb) (hp : v.IsP G Nk) (hW : Vg v.wF v.W1) (hM : LL v.wG v.wF M)
    (i : Fs × I) :
    (Sm fun j => v.Sig G Nk i j * mm v.D M j i) ∧ ∑' j, v.Sig G Nk i j * mm v.D M j i =
      ∑' φ, mm v.K (v.Y G Nk) i φ * M φ i - ∑' k, v.P G Nk k * mm (v.D1 i) M k i := by
  have hF := h.hF
  have hG := h.hG
  have hS := hp.Sig_gg h hb
  have hY := hp.Y_gg h hb
  have hKY : GG v.wF v.wG (mm v.K (v.Y G Nk)) := h.K_ll.mm_gg hF hF hG hY
  have s1 : Sm fun j => v.Sig G Nk i j * mm v.D M j i :=
    sm_vg_vd hF (hS.row hF i) ((h.D_ll.mm_ll hF hG hF hM).col hF i)
  have s2 : Sm fun φ => mm v.K (v.Y G Nk) i φ * M φ i := sm_vg_vd hG (hKY.row hF i) (hM.col hF i)
  obtain ⟨_, s3, e3⟩ := hp.RpM h hb hW (hM.gg hG hF) i
  refine ⟨s1, ?_⟩
  have e1 := congrFun (congrFun (assoc_gld hF hF hG hF hS h.D_ll hM) i) i
  rw [hp.SigD h] at e1
  refine e1.symm.trans ?_
  show ∑' φ, (mm v.K (v.Y G Nk) i φ - v.Rp G Nk i φ) * M φ i = _
  rw [← e3, ← s2.summable.tsum_sub s3.summable]
  exact tsum_congr fun φ => sub_mul _ _ _

/-- **(e.var)** per cell. -/
theorem evar (h : v.Ok) (hb : v.Okb) (hp : v.IsP G Nk) (hW : Vg v.wF v.W1) (g : v.Geo sh R sg R')
    (hcp : ∀ u, CovP (Um (sh u) (R u)) (Um (sg u) (R' u)) G Nk) (hM : LL v.wG v.wF M)
    (hMi : ∀ u, Itw (Um (sg u) (R' u)) (Um (sh u) (R u)) M M) (hc : IsCell C0 sh cell c0 e)
    (hd : IsCell D0 sg gcell d0 e') :
    (1 / 2 : ℝ) • ∑ c, ∑' j, v.Sig G Nk (cell c) j * (-mm v.D M j (cell c) - mm v.D M (cell c) j) +
      ∑ d, ∑' j, mm M v.K (gcell d) j * v.Y G Nk j (gcell d) = ∑ c, v.P G Nk (cell c) * v.bM M (cell c) := by
  have hF := h.hF
  have hG := h.hG
  have hS := hp.Sig_gg h hb
  have hY := hp.Y_gg h hb
  have hMg := hM.gg hG hF
  have hDM : LL v.wF v.wF (mm v.D M) := h.D_ll.mm_ll hF hG hF hM
  have hKY : GG v.wF v.wG (mm v.K (v.Y G Nk)) := h.K_ll.mm_gg hF hF hG hY
  have hPv := hp.P_vg h hb hW
  have cD : ∀ u, Itw (Um (sh u) (R u)) (Um (sh u) (R u)) (mm v.D M) (mm v.D M) := fun u =>
    Itw.comp1 hF hG hF (g.cov u).hU (g.cov u).hV (g.cov u).hU h.D_ll h.D_ll hMg hMg (g.cov u).D (hMi u)
  have cKY : ∀ u, Itw (Um (sh u) (R u)) (Um (sg u) (R' u)) (mm v.K (v.Y G Nk)) (mm v.K (v.Y G Nk)) := fun u =>
    Itw.comp1 hF hF hG (g.cov u).hU (g.cov u).hU (g.cov u).hV h.K_ll h.K_ll hY hY (g.cov u).K
      ((g.cov u).Y_itw h hb hp (hcp u))
  -- the two halves of the first trace agree
  have x1 : ∑ c, ∑' j, v.Sig G Nk (cell c) j * mm v.D M (cell c) j =
      ∑ c, ∑' j, v.Sig G Nk (cell c) j * mm v.D M j (cell c) := by
    have k := lab_swap (f := fun i j => mm v.D M i j * v.Sig G Nk j i) hc hc g.sh_neg g.sh_neg
      (fun u s s' => dens_inv (g.sh_inj u) (g.sh_inj u) (g.hl u) (g.hl u) (cD u)
        ((g.cov u).Sig_itw h hb hp (hcp u)) s s')
      (fun p => sm_vd_vg hF (hDM.row hF p) (hS.col hF p)) fun q => sm_vd_vg hF (hDM.col hF q) (hS.row hF q)
    refine Eq.trans (Finset.sum_congr rfl fun c _ => tsum_congr fun j => ?_)
      (k.trans (Finset.sum_congr rfl fun c _ => tsum_congr fun j => mul_comm _ _))
    rw [hp.Sig_symm h (cell c) j, mul_comm]
  -- the ghost trace
  have x2 : ∑ d, ∑' j, mm M v.K (gcell d) j * v.Y G Nk j (gcell d) =
      ∑ c, ∑' φ, mm v.K (v.Y G Nk) (cell c) φ * M φ (cell c) := by
    have k := lab_swap (f := fun i φ => mm v.K (v.Y G Nk) i φ * M φ i) hc hd g.sh_neg g.sg_neg
      (fun u s s' => dens_inv (g.sh_inj u) (g.sg_inj u) (g.hl u) (g.hl' u) (cKY u) (hMi u) s s')
      (fun p => sm_vg_vd hG (hKY.row hF p) (hM.col hF p)) fun q => sm_vg_vd hF (hKY.col hG q) (hM.row hG q)
    rw [k]
    refine Finset.sum_congr rfl fun d _ => ?_
    have a := congrFun (congrFun (assoc_dlg hG hF hF hG hM h.K_ll hY) (gcell d)) (gcell d)
    exact a.trans (tsum_congr fun p => mul_comm _ _)
  -- the tadpole trace
  have x3 : ∑ c, ∑' k, v.P G Nk k * mm (v.D1 (cell c)) M k (cell c) = ∑ c, v.P G Nk (cell c) * v.bM M (cell c) := by
    have k := lab_swap (f := fun i k => v.P G Nk k * mm (v.D1 i) M k i) hc hc g.sh_neg g.sh_neg
      (fun u s s' => g.dens_P h hp hcp hMg hMi u s s')
      (fun i => sm_vg_vd hF hPv (((h.E_dd i).mm_ll hF hG hF hM).col hF i))
      fun k => (((h.H_dd k).mm_ll hF hG hF hM).sm_diag hF).mul_left _
    rw [k]
    refine Finset.sum_congr rfl fun c _ => ?_
    have s : Sm fun i => mm (v.H (cell c)) M i i := ((h.H_dd (cell c)).mm_ll hF hG hF hM).sm_diag hF
    have e1 : v.bM M (cell c) = ∑' i, mm (v.H (cell c)) M i i := L_comm hG hF hMg (h.H_dd _)
    rw [e1, ← s.summable.tsum_mul_left]
    rfl
  have y1 : ∀ c, ∑' j, v.Sig G Nk (cell c) j * (-mm v.D M j (cell c) - mm v.D M (cell c) j) =
      -(∑' j, v.Sig G Nk (cell c) j * mm v.D M j (cell c)) - ∑' j, v.Sig G Nk (cell c) j * mm v.D M (cell c) j :=
    fun c => by
      have s1 := (hp.sig_DM h hb hW hM (cell c)).1
      have s2 : Sm fun j => v.Sig G Nk (cell c) j * mm v.D M (cell c) j :=
        sm_vg_vd hF (hS.row hF _) (hDM.row hF _)
      rw [← tsum_neg, ← s1.neg.summable.tsum_sub s2.summable]
      exact tsum_congr fun j => by ring
  simp only [y1, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [x1, x2]
  simp only [fun c => (hp.sig_DM h hb hW hM (cell c)).2, Finset.sum_sub_distrib]
  rw [x3]
  module

end YMFlow.Lib.Ward.VD.IsP

namespace YMFlow.Lib.Ward

open MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Frobenius ContDiff
open YMFlow
variable {N : ℕ}

/-- `log(e^{-sZ₁}e^Ae^{sZ₂})`. -/
def Psi (Z : Lie N × Lie N) (q : ℝ × Lie N) : Lie N := YMFlow.Lib.SUChart.skewL N (logSeries ((YMFlow.Lib.Taylor.cZ Z q.2 q.1 : SU N) : YMFlow.Lib.SUChart.Mat N))

theorem contDiff_cZ (Z : Lie N × Lie N) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun q : ℝ × Lie N => ((YMFlow.Lib.Taylor.cZ Z q.2 q.1 : SU N) : YMFlow.Lib.SUChart.Mat N) := by
  simp only [YMFlow.Lib.Taylor.cZ_val]
  exact ((YMFlow.Lib.SUChart.contDiff_exp_mat.comp (contDiff_fst.smul contDiff_const)).mul (YMFlow.Lib.Taylor.contDiff_EL.comp contDiff_snd)).mul
    (YMFlow.Lib.SUChart.contDiff_exp_mat.comp (contDiff_fst.smul contDiff_const))

theorem contDiffAt_Psi (Z : Lie N × Lie N) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Psi Z) (0, 0) := by
  have h3 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) logSeries
      ((fun q : ℝ × Lie N => ((YMFlow.Lib.Taylor.cZ Z q.2 q.1 : SU N) : YMFlow.Lib.SUChart.Mat N)) (0, 0)) := by
    show ContDiffAt ℝ _ logSeries ((YMFlow.Lib.Taylor.cZ Z 0 0 : SU N) : YMFlow.Lib.SUChart.Mat N)
    rw [YMFlow.Lib.Taylor.cZ_zero, YMFlow.Lib.Taylor.EL_zero]
    exact YMFlow.Lib.Taylor.contDiffAt_log_one
  have h4 := h3.comp ((0 : ℝ), (0 : Lie N)) (contDiff_cZ Z).contDiffAt
  exact (YMFlow.Lib.SUChart.skewL N).contDiff.contDiffAt.comp _ h4

theorem Psi_zero_zero (Z : Lie N × Lie N) : Psi Z (0, 0) = 0 := by
  unfold Psi; rw [YMFlow.Lib.Taylor.cZ_zero]; exact (YMFlow.Lib.Taylor.eventually_good (N := N)).self_of_nhds.1.self_of_nhds

/-- The radius on which everything is regular. -/
structure Rad (H : HaarChart N) (Z : Lie N × Lie N) (ρ K : ℝ) : Prop where
  pos : 0 < ρ
  lt : ρ < H.r
  K0 : 0 ≤ K
  good : ∀ A : Lie N, ‖A‖ < ρ → YMFlow.Lib.Taylor.GoodA A
  smooth : ∀ A : Lie N, ‖A‖ < ρ → ContDiffAt ℝ 2 (YMFlow.Lib.Taylor.ww Z) A
  cont : ∀ (s : ℝ) (A : Lie N), |s| < ρ → ‖A‖ < ρ → ContinuousAt (Psi Z) (s, A)
  exp : ∀ (s : ℝ) (A : Lie N), |s| < ρ → ‖A‖ < ρ → expSU (Psi Z (s, A)) = YMFlow.Lib.Taylor.cZ Z A s
  ball : ∀ (s : ℝ) (A : Lie N), |s| < ρ → ‖A‖ < ρ → ‖Psi Z (s, A)‖ < H.r
  lip : ∀ (s s' : ℝ) (A : Lie N), |s| < ρ → |s'| < ρ → ‖A‖ < ρ → ‖Psi Z (s, A) - Psi Z (s', A)‖ ≤ K * |s - s'|

theorem exists_rad (H : HaarChart N) (Z : Lie N × Lie N) : ∃ ρ K : ℝ, Rad H Z ρ K := by
  obtain ⟨O, hOo, h1O, hO⟩ := YMFlow.Lib.Taylor.exists_good_nhd (N := N)
  obtain ⟨K, t, ht, hK⟩ := ((contDiffAt_Psi Z).of_le (m := 1) (by simp)).exists_lipschitzOnWith
  have e1 : ∀ᶠ q : ℝ × Lie N in 𝓝 (0, 0), YMFlow.Lib.Taylor.GoodA q.2 ∧ ContDiffAt ℝ 2 (YMFlow.Lib.Taylor.ww Z) q.2 :=
    (continuous_snd.tendsto ((0 : ℝ), (0 : Lie N))).eventually
      (YMFlow.Lib.Taylor.eventually_good.and ((YMFlow.Lib.Taylor.contDiffAt_ww Z 2).eventually (by simp)))
  have e2 : ∀ᶠ q : ℝ × Lie N in 𝓝 (0, 0), ContDiffAt ℝ 1 (Psi Z) q :=
    ((contDiffAt_Psi Z).of_le (m := 1) (by simp)).eventually (by simp)
  have e3 : ∀ᶠ q : ℝ × Lie N in 𝓝 (0, 0), ((YMFlow.Lib.Taylor.cZ Z q.2 q.1 : SU N) : YMFlow.Lib.SUChart.Mat N) ∈ O := by
    refine (contDiff_cZ Z (n := 0)).continuous.continuousAt.preimage_mem_nhds (hOo.mem_nhds ?_)
    show ((YMFlow.Lib.Taylor.cZ Z 0 0 : SU N) : YMFlow.Lib.SUChart.Mat N) ∈ O
    rw [YMFlow.Lib.Taylor.cZ_zero, YMFlow.Lib.Taylor.EL_zero]; exact h1O
  have e4 : ∀ᶠ q : ℝ × Lie N in 𝓝 (0, 0), Psi Z q ∈ Metric.ball (0 : Lie N) H.r :=
    (contDiffAt_Psi Z).continuousAt.preimage_mem_nhds (by
      rw [Psi_zero_zero]; exact Metric.ball_mem_nhds _ H.r_pos)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and (e4.and ht))))
  have hρ : 0 < min δ (H.r / 2) := lt_min hδ (by linarith [H.r_pos])
  have k : ∀ (s : ℝ) (A : Lie N), |s| < min δ (H.r / 2) → ‖A‖ < min δ (H.r / 2) → dist (s, A) ((0 : ℝ), (0 : Lie N)) < δ := by
    intro s A hs hA
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right]
    exact ⟨hs.trans_le (min_le_left _ _), hA.trans_le (min_le_left _ _)⟩
  refine ⟨min δ (H.r / 2), K, hρ, (min_le_right _ _).trans_lt (by linarith [H.r_pos]), K.2, fun A hA => ?_, fun A hA => ?_,
    fun s A hs hA => ?_, fun s A hs hA => ?_, fun s A hs hA => ?_, fun s s' A hs hs' hA => ?_⟩
  · exact (h (k 0 A (by simpa using hρ) hA)).1.1
  · exact (h (k 0 A (by simpa using hρ) hA)).1.2
  · exact (h (k s A hs hA)).2.1.continuousAt
  · exact (hO _ (h (k s A hs hA)).2.2.1).2 (YMFlow.Lib.Taylor.cZ Z A s).2
  · exact mem_ball_zero_iff.1 (h (k s A hs hA)).2.2.2.1
  · have := hK.dist_le_mul _ (h (k s A hs hA)).2.2.2.2 _ (h (k s' A hs' hA)).2.2.2.2
    rw [dist_eq_norm, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)] at this
    exact this

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.Rad

open MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Frobenius ContDiff
open YMFlow
variable {N : ℕ}
variable {H : HaarChart N} {Z : Lie N × Lie N} {ρ K : ℝ} (h : Rad H Z ρ K)
include h

theorem zero {A : Lie N} (hA : ‖A‖ < ρ) : Psi Z (0, A) = A := by
  unfold Psi; rw [YMFlow.Lib.Taylor.cZ_zero]; exact (h.good A hA).1.self_of_nhds

theorem sub : Metric.ball (0 : Lie N) ρ ⊆ Metric.ball (0 : Lie N) H.r := Metric.ball_subset_ball h.lt.le

/-- The transported test function is supported in the ball of radius `ρ`. -/
theorem supp {g : Lie N → ℝ} {ρ' : ℝ} (hρ' : ρ' < ρ) (hg : ∀ A, g A ≠ 0 → ‖A‖ < ρ') {s : ℝ} (hs : |s| < ρ)
    (hs' : K * |s| ≤ ρ - ρ') {V : SU N} (hV : gF H g (expSU ((-s) • Z.1) * V * expSU (s • Z.2)) ≠ 0) :
    ∃ A : Lie N, ‖A‖ < ρ ∧ V = expSU A := by
  by_cases hm : expSU ((-s) • Z.1) * V * expSU (s • Z.2) ∈ expSU '' Metric.ball (0 : Lie N) H.r
  · obtain ⟨B, hB, e⟩ := hm
    rw [← e, gF_exp H g hB] at hV
    have nB := hg B hV
    have hns : |-s| < ρ := by rwa [abs_neg]
    refine ⟨Psi Z (-s, B), ?_, ?_⟩
    · have l := h.lip (-s) 0 B hns (by simpa using h.pos) (nB.trans hρ')
      rw [h.zero (nB.trans hρ'), sub_zero, abs_neg] at l
      have := norm_add_le (Psi Z (-s, B) - B) B
      rw [sub_add_cancel] at this
      linarith
    · rw [h.exp (-s) B hns (nB.trans hρ')]
      unfold YMFlow.Lib.Taylor.cZ
      rw [e, neg_neg, neg_smul, neg_smul, YMFlow.Lib.SUChart.expSU_neg, YMFlow.Lib.SUChart.expSU_neg]
      group
  · exact absurd (gF_off H g hm) hV

/-- The integral of the transported test function does not depend on `s`. -/
theorem integral_const {g : Lie N → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) {ρ' : ℝ} (hρ' : ρ' < ρ)
    (hs0 : ∀ A, g A ≠ 0 → ‖A‖ < ρ') {s : ℝ} (hs : |s| < ρ) (hs' : K * |s| ≤ ρ - ρ') :
    ∫ A in Metric.ball (0 : Lie N) ρ, g (Psi Z (s, A)) * H.J A = ∫ A in Metric.ball (0 : Lie N) H.r, g A * H.J A := by
  rw [← setIntegral_transport H hg hgs (measurePreserving_mulmul (expSU ((-s) • Z.1)) (expSU (s • Z.2))) fun V hV => ?_]
  · refine Eq.trans ?_ (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball h.sub fun X hX => ?_).symm
    · refine setIntegral_congr_fun measurableSet_ball fun A hA => ?_
      have nA := mem_ball_zero_iff.1 hA
      have e : expSU ((-s) • Z.1) * expSU A * expSU (s • Z.2) = expSU (Psi Z (s, A)) := (h.exp s A hs nA).symm
      simp only [e, gF_exp H g (mem_ball_zero_iff.2 (h.ball s A hs nA))]
    · by_contra hne
      obtain ⟨A, hA, e⟩ := h.supp hρ' hs0 hs hs' (left_ne_zero_of_mul hne)
      refine hX.2 ?_
      have a1 := H.inv_left X hX.1
      rw [e, H.inv_left A (h.sub (mem_ball_zero_iff.2 hA))] at a1
      rw [← a1]; exact mem_ball_zero_iff.2 hA
  · by_contra hne
    obtain ⟨A, hA, e⟩ := h.supp hρ' hs0 hs hs' hne
    exact hV ⟨A, h.sub (mem_ball_zero_iff.2 hA), e.symm⟩

theorem J_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ A ∈ Metric.ball (0 : Lie N) ρ, |H.J A| ≤ C := by
  have hc : IsCompact (Metric.closedBall (0 : Lie N) ρ) := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn ((continuousOn_J H).mono (Metric.closedBall_subset_ball h.lt))
  exact ⟨max C 0, le_max_right _ _, fun A hA => (hC A (Metric.ball_subset_closedBall hA)).trans (le_max_left _ _)⟩

theorem contOn_ww : ContinuousOn (YMFlow.Lib.Taylor.ww Z) (Metric.ball (0 : Lie N) ρ) := fun A hA =>
  (h.smooth A (mem_ball_zero_iff.1 hA)).continuousAt.continuousWithinAt

/-- **The weak form of the invariance.** -/
theorem weak {g : Lie N → ℝ} (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g)
    (hsub : tsupport g ⊆ Metric.ball (0 : Lie N) ρ) :
    ∫ A in Metric.ball (0 : Lie N) ρ, fderiv ℝ g A (YMFlow.Lib.Taylor.ww Z A) * H.J A = 0 := by
  obtain ⟨ρ', hρ', hsub'⟩ := exists_lt_subset_ball hgs.isClosed hsub
  have hs0 : ∀ A, g A ≠ 0 → ‖A‖ < ρ' := fun A hA => mem_ball_zero_iff.1 (hsub' (subset_tsupport g hA))
  obtain ⟨CJ, hCJ, hJ⟩ := h.J_bound
  obtain ⟨Lg, hL⟩ := hg.lipschitzWith_of_hasCompactSupport hgs (by simp)
  have hgc := hg.continuous
  have hfin : volume (Metric.ball (0 : Lie N) ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have hJc : ContinuousOn H.J (Metric.ball (0 : Lie N) ρ) := (continuousOn_J H).mono h.sub
  have hFc : ∀ s : ℝ, |s| < ρ → ContinuousOn (fun A => g (Psi Z (s, A)) * H.J A) (Metric.ball (0 : Lie N) ρ) := by
    intro s hs
    refine ContinuousOn.mul (fun A hA => ?_) hJc
    have c := h.cont s A hs (mem_ball_zero_iff.1 hA)
    have c2 : ContinuousAt (fun B : Lie N => Psi Z (s, B)) A :=
      ContinuousAt.comp (f := fun B : Lie N => (s, B)) c (continuous_const.prodMk continuous_id).continuousAt
    exact (hgc.continuousAt.comp c2).continuousWithinAt
  have key := hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume.restrict (Metric.ball (0 : Lie N) ρ))
    (F := fun (s : ℝ) A => g (Psi Z (s, A)) * H.J A) (F' := fun A => fderiv ℝ g A (YMFlow.Lib.Taylor.ww Z A) * H.J A) (x₀ := (0 : ℝ))
    (s := Metric.ball (0 : ℝ) ρ) (bound := fun _ => Lg * K * CJ) (Metric.ball_mem_nhds _ h.pos) ?_ ?_ ?_ ?_ ?_ ?_
  · refine key.2.unique ((hasDerivAt_const (0 : ℝ) (∫ A in Metric.ball (0 : Lie N) H.r, g A * H.J A)).congr_of_eventuallyEq ?_)
    have t : Tendsto (fun s : ℝ => K * |s|) (𝓝 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => K * |s| := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) h.pos, t.eventually (gt_mem_nhds (sub_pos.2 hρ'))] with s hs hs'
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    exact h.integral_const hgc hgs hρ' hs0 hs hs'.le
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) h.pos] with s hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    exact (hFc s hs).aestronglyMeasurable measurableSet_ball
  · have hz : ContinuousOn (fun A => g A * H.J A) (Metric.ball (0 : Lie N) ρ) := hgc.continuousOn.mul hJc
    obtain ⟨Cg, hCg⟩ := hgc.bounded_above_of_compact_support hgs
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Lie N) ρ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    refine Integrable.of_bound ((hFc 0 (by simpa using h.pos)).aestronglyMeasurable measurableSet_ball) (Cg * CJ) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    rw [norm_mul]
    exact mul_le_mul (hCg _) (hJ A hA) (norm_nonneg _) ((norm_nonneg _).trans (hCg 0))
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ hJc) measurableSet_ball
    exact (hg.continuous_fderiv (by simp)).continuousOn.clm_apply h.contOn_ww
  · filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs hs'
    have nA := mem_ball_zero_iff.1 hA
    have l1 := hL.dist_le_mul (Psi Z (s, A)) (Psi Z (s', A))
    rw [dist_eq_norm (Psi Z (s, A))] at l1
    have l2 := l1.trans (mul_le_mul_of_nonneg_left (h.lip s s' A hs hs' nA) Lg.2)
    rw [Real.dist_eq, ← sub_mul, abs_mul, Real.coe_nnabs]
    have b0 : |(Lg : ℝ) * K * CJ| = Lg * K * CJ := abs_of_nonneg (mul_nonneg (mul_nonneg Lg.2 h.K0) hCJ)
    rw [Real.dist_eq] at l2 ⊢
    calc _ ≤ ((Lg : ℝ) * (K * |s - s'|)) * CJ := mul_le_mul l2 (hJ A hA) (abs_nonneg _) (mul_nonneg Lg.2 (mul_nonneg h.K0 (abs_nonneg _)))
      _ = |(Lg : ℝ) * K * CJ| * |s - s'| := by rw [b0]; ring
  · exact integrableOn_const hfin
  · filter_upwards [ae_restrict_mem measurableSet_ball] with A hA
    have nA := mem_ball_zero_iff.1 hA
    have hd : HasFDerivAt g (fderiv ℝ g A) (Psi Z (0, A)) := by
      rw [h.zero nA]; exact (hg.differentiable (by simp) A).hasFDerivAt
    have h1 : HasDerivAt (fun s => Psi Z (s, A)) (YMFlow.Lib.Taylor.ww Z A) 0 := (h.good A nA).hasDerivAt_log Z
    exact (hd.comp_hasDerivAt (0 : ℝ) h1).mul_const _

theorem diff_J {A : Lie N} (hA : ‖A‖ < ρ) : ContDiffAt ℝ 2 H.J A := by
  have k : ∀ n : ℕ, ContDiffAt ℝ n H.J A := fun n =>
    (H.J_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (h.sub (mem_ball_zero_iff.2 hA)))).of_le
      (by exact_mod_cast le_top)
  exact k 2

/-- The component `β` of `w_Z`, times `J`. -/
theorem smooth_comp {A : Lie N} (hA : ‖A‖ < ρ) (β : LieIdx N) :
    ContDiffAt ℝ 2 (fun A => inner ℝ (lieBasis N β) (YMFlow.Lib.Taylor.ww Z A) * H.J A) A :=
  (contDiffAt_const.inner ℝ (h.smooth A hA)).mul (h.diff_J hA)

/-- **`div(Jw_Z) = 0` near `0`**, in components. -/
theorem div_zero {A : Lie N} (hA : ‖A‖ < ρ) :
    ∑ β, fderiv ℝ (fun A => inner ℝ (lieBasis N β) (YMFlow.Lib.Taylor.ww Z A) * H.J A) A (lieBasis N β) = 0 := by
  have hB : IsOpen (Metric.ball (0 : Lie N) ρ) := Metric.isOpen_ball
  have hc : ∀ β, ContinuousOn (fun A => fderiv ℝ (fun A => inner ℝ (lieBasis N β) (YMFlow.Lib.Taylor.ww Z A) * H.J A) A (lieBasis N β))
      (Metric.ball (0 : Lie N) ρ) := fun β A hA => by
    have c := (h.smooth_comp (mem_ball_zero_iff.1 hA) β).fderiv_right (m := 1) (by norm_num)
    exact (c.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  refine zero_of_weak hB (f := fun A => ∑ β, fderiv ℝ (fun A => inner ℝ (lieBasis N β) (YMFlow.Lib.Taylor.ww Z A) * H.J A) A (lieBasis N β))
    (continuousOn_finsetSum _ fun β _ => hc β) ?_ A (mem_ball_zero_iff.2 hA)
  intro g hg hgs hsub
  have hhc : ∀ β, ContinuousOn (fun A => inner ℝ (lieBasis N β) (YMFlow.Lib.Taylor.ww Z A) * H.J A) (Metric.ball (0 : Lie N) ρ) :=
    fun β A hA => (h.smooth_comp (mem_ball_zero_iff.1 hA) β).continuousAt.continuousWithinAt
  have hg' : ∀ v, Continuous fun A => fderiv ℝ g A v := fun v => (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgs' : ∀ v, HasCompactSupport fun A => fderiv ℝ g A v := fun v => hgs.fderiv_apply (𝕜 := ℝ) v
  have hsub' : ∀ v, tsupport (fun A => fderiv ℝ g A v) ⊆ Metric.ball (0 : Lie N) ρ := fun v =>
    (tsupport_fderiv_apply_subset ℝ v).trans hsub
  have i1 : ∀ β, Integrable fun A => g A * fderiv ℝ (fun A => inner ℝ (lieBasis N β) (YMFlow.Lib.Taylor.ww Z A) * H.J A) A (lieBasis N β) :=
    fun β => (continuous_mul_of_tsupport hB hg.continuous hsub (hc β)).integrable_of_hasCompactSupport (hgs.mul_right)
  have i2 : ∀ β, Integrable fun A => fderiv ℝ g A (lieBasis N β) * (inner ℝ (lieBasis N β) (YMFlow.Lib.Taylor.ww Z A) * H.J A) :=
    fun β => (continuous_mul_of_tsupport hB (hg' _) (hsub' _) (hhc β)).integrable_of_hasCompactSupport (hgs' _).mul_right
  have i3 : ∀ β, Integrable fun A => g A * (inner ℝ (lieBasis N β) (YMFlow.Lib.Taylor.ww Z A) * H.J A) :=
    fun β => (continuous_mul_of_tsupport hB hg.continuous hsub (hhc β)).integrable_of_hasCompactSupport hgs.mul_right
  have ibp : ∀ β, ∫ A, g A * fderiv ℝ (fun A => inner ℝ (lieBasis N β) (YMFlow.Lib.Taylor.ww Z A) * H.J A) A (lieBasis N β) =
      -∫ A, fderiv ℝ g A (lieBasis N β) * (inner ℝ (lieBasis N β) (YMFlow.Lib.Taylor.ww Z A) * H.J A) := fun β =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i2 β) (i1 β) (i3 β)
      (fun x _ => hg.differentiable (by simp) x) fun x hx =>
      (h.smooth_comp (mem_ball_zero_iff.1 (hsub hx)) β).differentiableAt two_ne_zero
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun β _ => i1 β, Finset.sum_congr rfl fun β _ => ibp β, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun β _ => i2 β, neg_eq_zero, ← h.weak hg hgs hsub]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
  · refine integral_congr_ae (Eventually.of_forall fun A => ?_)
    show _ = fderiv ℝ g A (YMFlow.Lib.Taylor.ww Z A) * H.J A
    conv_rhs => rw [YMFlow.Lib.SUChart.lie_eq_sum (YMFlow.Lib.Taylor.ww Z A), map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ => by rw [map_smul, smul_eq_mul]; ring
  · have : fderiv ℝ g x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hsub (tsupport_fderiv_subset ℝ h'))
    rw [this]; simp

/-- **`D(-log(J/J(0)))[w_Z] = div w_Z` near `0`.** -/
theorem log_div {A : Lie N} (hA : ‖A‖ < ρ) : fderiv ℝ (logUpsilonNeg H) A (YMFlow.Lib.Taylor.ww Z A) =
    ∑ β, inner ℝ (lieBasis N β) (fderiv ℝ (YMFlow.Lib.Taylor.ww Z) A (lieBasis N β)) := by
  have hJ := H.J_pos A (h.sub (mem_ball_zero_iff.2 hA))
  have hJ0 := H.J_pos 0 (Metric.mem_ball_self H.r_pos)
  have dJ : HasFDerivAt H.J (fderiv ℝ H.J A) A := ((h.diff_J hA).differentiableAt two_ne_zero).hasFDerivAt
  have dw : HasFDerivAt (YMFlow.Lib.Taylor.ww Z) (fderiv ℝ (YMFlow.Lib.Taylor.ww Z) A) A := ((h.smooth A hA).differentiableAt two_ne_zero).hasFDerivAt
  have d1 : HasFDerivAt (logUpsilonNeg H) (-((H.J A)⁻¹ • fderiv ℝ H.J A)) A := by
    have k := ((dJ.mul_const (H.J 0)⁻¹).log (by positivity)).neg
    refine HasFDerivAt.congr_fderiv (f := logUpsilonNeg H) k ?_
    ext v
    simp only [neg_apply, smul_apply, smul_eq_mul]
    field_simp
  have d2 : ∀ β, fderiv ℝ (fun A => inner ℝ (lieBasis N β) (YMFlow.Lib.Taylor.ww Z A) * H.J A) A (lieBasis N β) =
      inner ℝ (lieBasis N β) (YMFlow.Lib.Taylor.ww Z A) * fderiv ℝ H.J A (lieBasis N β) +
        H.J A * inner ℝ (lieBasis N β) (fderiv ℝ (YMFlow.Lib.Taylor.ww Z) A (lieBasis N β)) := fun β => by
    have k := (((innerSL ℝ (lieBasis N β)).hasFDerivAt (x := YMFlow.Lib.Taylor.ww Z A)).comp A dw).mul dJ
    have k2 := congrArg (fun L => L (lieBasis N β)) (HasFDerivAt.fderiv (f := fun A => inner ℝ (lieBasis N β) (YMFlow.Lib.Taylor.ww Z A) * H.J A) k)
    refine k2.trans ?_
    simp [innerSL_apply_apply]
  have e := h.div_zero hA
  simp only [d2, Finset.sum_add_distrib, ← Finset.mul_sum] at e
  have e2 : ∑ β, inner ℝ (lieBasis N β) (YMFlow.Lib.Taylor.ww Z A) * fderiv ℝ H.J A (lieBasis N β) = fderiv ℝ H.J A (YMFlow.Lib.Taylor.ww Z A) := by
    conv_rhs => rw [YMFlow.Lib.SUChart.lie_eq_sum (YMFlow.Lib.Taylor.ww Z A), map_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [map_smul, smul_eq_mul]
  rw [e2] at e
  rw [d1.fderiv]
  simp only [neg_apply, smul_apply, smul_eq_mul]
  rw [eq_neg_of_add_eq_zero_left e]
  field_simp

end YMFlow.Lib.Ward.Rad

namespace YMFlow.Lib.Ward

open MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Frobenius ContDiff
open YMFlow
variable {N : ℕ}

/-- **The divergence identity of Haar measure.** -/
theorem haar_log (H : HaarChart N) (Z : Lie N × Lie N) : ∀ᶠ A in 𝓝 (0 : Lie N),
    fderiv ℝ (logUpsilonNeg H) A (YMFlow.Lib.Taylor.ww Z A) = ∑ β, inner ℝ (lieBasis N β) (fderiv ℝ (YMFlow.Lib.Taylor.ww Z) A (lieBasis N β)) := by
  obtain ⟨ρ, K, h⟩ := exists_rad H Z
  filter_upwards [Metric.ball_mem_nhds (0 : Lie N) h.pos] with A hA
  exact h.log_div (mem_ball_zero_iff.1 hA)

/-- `-log(J/J(0))` is smooth near `0`. -/
theorem contDiffAt_logUps (H : HaarChart N) (n : ℕ) : ContDiffAt ℝ n (logUpsilonNeg H) 0 := by
  have hJ0 := H.J_pos 0 (Metric.mem_ball_self H.r_pos)
  have h1 : ContDiffAt ℝ n H.J 0 :=
    (H.J_smooth.contDiffAt (Metric.ball_mem_nhds _ H.r_pos)).of_le (by exact_mod_cast le_top)
  exact ((h1.div_const _).log (by positivity)).neg

theorem logUps_ad (H : HaarChart N) (g : SU N) {X : Lie N} (hX : X ∈ Metric.ball (0 : Lie N) H.r) :
    logUpsilonNeg H (adSU g X) = logUpsilonNeg H X := by
  unfold logUpsilonNeg; rw [J_ad H g hX]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

open scoped Topology
open Filter
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem kF_symm (W : LocalTerms N c Cj) (X : Lie N) (i j : FLab N) (t : ℝ) : YMFlow.Lib.Taylor.kF W X i j t = YMFlow.Lib.Taylor.kF W X j i t := by
  unfold YMFlow.Lib.Taylor.kF
  refine tsum_congr fun p => ?_
  exact YMFlow.Lib.Taylor.dD_swap _ 0 _ _ [] (YMFlow.Lib.Taylor.term_SmL W X t p _ _)

/-- The three sums of the stationary gauge identity, as functions of `t`. -/
def S1 (W : LocalTerms N c Cj) (X : Lie N) (φ₀ : GLab N) (i j : FLab N) (t : ℝ) : ℝ :=
  ∑ e ∈ YMFlow.Lib.Misc.sL φ₀.1, ∑ γ : LieIdx N, YMFlow.Lib.Taylor.phi3F W X i j (e, γ) t * YMFlow.Lib.Taylor.dF X [] (e, γ) φ₀ t

def S2 (W : LocalTerms N c Cj) (X : Lie N) (φ₀ : GLab N) (i j : FLab N) (t : ℝ) : ℝ :=
  ∑ e ∈ YMFlow.Lib.Misc.sL φ₀.1, ∑ γ : LieIdx N, YMFlow.Lib.Taylor.dF X [YMFlow.Lib.Taylor.dirOf i] (e, γ) φ₀ t * YMFlow.Lib.Taylor.kF W X (e, γ) j t

def S3 (W : LocalTerms N c Cj) (X : Lie N) (φ₀ : GLab N) (i j : FLab N) (t : ℝ) : ℝ :=
  ∑ e ∈ YMFlow.Lib.Misc.sL φ₀.1, ∑ γ : LieIdx N, YMFlow.Lib.Taylor.kF W X i (e, γ) t * YMFlow.Lib.Taylor.dF X [YMFlow.Lib.Taylor.dirOf j] (e, γ) φ₀ t

theorem stat_sum (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ)
    (hst : ∀ (e : Link ℤ) (Y : Lie N),
      HasDerivAt (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0)
    (φ₀ : GLab N) (i j : FLab N) : S1 W X φ₀ i j t + S2 W X φ₀ i j t + S3 W X φ₀ i j t = 0 := by
  have h := YMFlow.Lib.Taylor.stat_fun W X t hst φ₀.1 (lieBasis N φ₀.2) (YMFlow.Lib.Taylor.dirOf i) (YMFlow.Lib.Taylor.dirOf j)
  refine Eq.trans ?_ h
  simp only [S1, S2, S3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun γ _ => ?_
  rw [kF_symm W X (e, γ) j]
  simp only [YMFlow.Lib.Taylor.phi3F, YMFlow.Lib.Taylor.kF, YMFlow.Lib.Taylor.dF, YMFlow.Lib.Taylor.dirOf, YMFlow.Lib.Taylor.Gd]
  ring

theorem cd_phi3F (W : LocalTerms N c Cj) (X : Lie N) (i j k : FLab N) (n : ℕ) :
    ContDiffAt ℝ n (YMFlow.Lib.Taylor.phi3F W X i j k) 0 :=
  (YMFlow.Lib.Taylor.contDiff_tsum_dD W X (YMFlow.Lib.Taylor.dirOf i) [YMFlow.Lib.Taylor.dirOf j, YMFlow.Lib.Taylor.dirOf k] n).contDiffAt

theorem cd_kF (W : LocalTerms N c Cj) (X : Lie N) (i j : FLab N) (n : ℕ) : ContDiffAt ℝ n (YMFlow.Lib.Taylor.kF W X i j) 0 :=
  (YMFlow.Lib.Taylor.contDiff_tsum_dD W X (YMFlow.Lib.Taylor.dirOf i) [YMFlow.Lib.Taylor.dirOf j] n).contDiffAt

end YMFlow.Lib.Ward

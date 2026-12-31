module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor33
public import YMFlow.Lib.Ward.Ward02
public import YMFlow.Lib.Ward.Ward03

/-!
# YMFlow.Lib.Ward.Ward04

Library subject `Ward`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.Wid`
- `YMFlow.M3.Proofs.Spin.KD`
- `YMFlow.M3.Proofs.Ward.Wid2`
- `YMFlow.M3.Proofs.Ward.Var`
- `YMFlow.M3.Proofs.Ward.WV1`
- `YMFlow.M3.Proofs.Ward.Cov`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward.VD.IsP

variable {F Gp : Type} {v : VD F Gp}
variable {G : F → F → T3} {Nk : Gp → F → T3}

/-- The cubic term. -/
theorem T3_eq (h : v.Ok) (hp : v.IsP G Nk) (i : F) (φ : Gp) :
    (1 / 2 : ℝ) • L G (mm (v.S i) (mm G fun a b => ∑ j ∈ v.supp φ, v.D j φ * v.S j a b)) =
      -(L G (mm (v.S i) (v.B φ)) + L G (mm (v.R i) (mm Nk (v.B φ))) + tr (mm (v.D1 i) (mm Nk (v.B φ))) -
        L (mm v.D Nk) (mm (v.D1 i) (mm Nk (v.B φ)))) := by
  classical
  have hF := h.hF
  have hG := h.hG
  have hKB : DD v.wF v.wF (mm v.K (v.B φ)) := h.K_ll.mm_dd hF hF hF (h.B_dd φ)
  have hNB : GD v.wG v.wF (mm Nk (v.B φ)) := hp.N_gg.mm_dd hG hF hF (h.B_dd φ)
  have hSG : ∀ X, DD v.wF v.wF X → DD v.wF v.wF (mm (v.S i) (mm G X)) := fun X hX =>
    (h.S_dd i).sandwich hF hF hF hF hp.G_gg hX
  have e1 : (fun a b => ∑ j ∈ v.supp φ, v.D j φ * v.S j a b) =
      fun a b => -(mm v.K (v.B φ) a b + tp (mm v.K (v.B φ)) a b) := by funext a b; exact h.Sphi φ a b
  have sG : ∀ {X : F → F → T3}, DD v.wF v.wF X → ∀ a c, Sm fun b => G a b * X b c := fun hX a c =>
    sm_vg_vd hF (hp.G_gg.row hF a) (hX.col hF c)
  have sS : ∀ {X : F → F → T3}, DD v.wF v.wF X → ∀ a c, Sm fun b => v.S i a b * mm G X b c := fun hX a c =>
    sm_vd_vg hF ((h.S_dd i).row hF a) (((hp.G_gg.mm_dd hF hF hF hX).gg hF hF).col hF c)
  -- the transposed term
  have e2 : L G (mm (v.S i) (mm G (tp (mm v.K (v.B φ))))) = L G (mm (v.S i) (mm G (mm v.K (v.B φ)))) := by
    have tG : tp G = G := by funext a b; exact hp.G_symm b a
    have tS : tp (v.S i) = v.S i := by funext a b; exact h.S_symm' i b a
    rw [cyc4 hF hF hF hF hp.G_gg (h.S_dd i) hp.G_gg hKB.tp, ← hp.L_G_tp h (hKB.tp.sandwich hF hF hF hF hp.G_gg
      (h.S_dd i)), tp_mm, tp_mm, tG, tS]
    show L G (mm (mm (v.S i) G) (mm v.K (v.B φ))) = _
    rw [assoc_dlg_dd h hp i hKB]
  have e3 : mm G (mm v.K (v.B φ)) = fun a b => v.B φ a b - mm v.D (mm Nk (v.B φ)) a b := by
    rw [← assoc_gld hF hF hF hF hp.G_gg h.K_ll ((h.B_dd φ).ll hF hF), hp.GK_eq,
      mm_sub_left (fun a c => sm_vg_vd hF (I3_gg.row hF a) ((h.B_dd φ).col hF c))
        (fun a c => sm_vg_vd hF ((hp.DN_gg h).row hF a) ((h.B_dd φ).col hF c)), mm_one_left,
      assoc_dgd hF hG hF hF h.D_ll hp.N_gg ((h.B_dd φ).ll hF hF)]
  have hDNB : GG v.wF v.wF (mm v.D (mm Nk (v.B φ))) := h.D_ll.mm_gg hF hG hF (hNB.gg hF hG)
  have e4 : mm (v.S i) (fun a b => v.B φ a b - mm v.D (mm Nk (v.B φ)) a b) =
      fun a b => mm (v.S i) (v.B φ) a b + (mm (v.R i) (mm Nk (v.B φ)) a b +
        mm v.K (mm (v.D1 i) (mm Nk (v.B φ))) a b) := by
    have e5 : mm (v.S i) (mm v.D (mm Nk (v.B φ))) = fun a b => -(mm (v.R i) (mm Nk (v.B φ)) a b +
        mm v.K (mm (v.D1 i) (mm Nk (v.B φ))) a b) := by
      rw [← assoc_dlg hF hF hG hF ((h.S_dd i).ll hF hF) h.D_ll (hNB.gg hF hG), h.SD, mm_neg_left,
        mm_add_left (fun a c => sm_vd_vg hG ((h.R_dd i).row hF a) ((hNB.gg hF hG).col hF c))
          (fun a c => sm_vd_vg hG ((h.K_ll.mm_dd hF hF hG (h.E_dd i)).row hF a) ((hNB.gg hF hG).col hF c)),
        assoc_gdg hF hF hG hF (h.K_ll.gg hF hF) (h.E_dd i) (hNB.gg hF hG)]
    have e6 := mm_add_right (A := v.S i) (B := v.B φ) (C := fun a b => -mm v.D (mm Nk (v.B φ)) a b)
      (fun a c => sm_vd_vg hF ((h.S_dd i).row hF a) (((h.B_dd φ).gg hF hF).col hF c))
      (fun a c => by
        have := (sm_vd_vg hF ((h.S_dd i).row hF a) (hDNB.col hF c)).neg
        simpa only [mul_neg] using this)
    simp only [← sub_eq_add_neg] at e6
    rw [e6, mm_neg_right, e5]
    funext a b; ring
  have hRNB : DD v.wF v.wF (mm (v.R i) (mm Nk (v.B φ))) := (h.R_dd i).mm_gd hF hG hF hNB
  have hENB : DD v.wF v.wF (mm (v.D1 i) (mm Nk (v.B φ))) := (h.E_dd i).mm_gd hF hG hF hNB
  have e7 : L G (mm (v.S i) (mm G (mm v.K (v.B φ)))) = L G (mm (v.S i) (v.B φ)) +
      L G (mm (v.R i) (mm Nk (v.B φ))) + tr (mm (v.D1 i) (mm Nk (v.B φ))) -
        L (mm v.D Nk) (mm (v.D1 i) (mm Nk (v.B φ))) := by
    rw [e3, e4, L_add hF hF hp.G_gg ((h.S_dd i).mm_dd hF hF hF (h.B_dd φ))
      (hRNB.add hF hF (h.K_ll.mm_dd hF hF hF hENB)), L_add hF hF hp.G_gg hRNB (h.K_ll.mm_dd hF hF hF hENB),
      hp.L_GK h hENB]
    abel
  rw [e1, mm_neg_right, mm_neg_right, L_neg, smul_neg, mm_add_right (sG hKB) (sG hKB.tp),
    mm_add_right (sS hKB) (sS hKB.tp), L_add hF hF hp.G_gg (hSG _ hKB) (hSG _ hKB.tp), e2, half_add_self, e7]

end YMFlow.Lib.Ward.VD.IsP

namespace YMFlow.Lib.Ward

open Filter Topology
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_sandwich {ι : Type*} (H : ι → LieEnd N) (hs : ∀ a b, Summable fun p => H p a b)
    (M M' : LieEnd N) (α β : LieIdx N) : Summable fun p => (M.transpose * H p * M') α β := by
  have hkey : ∀ p, (M.transpose * H p * M') α β = ∑ δ, ∑ γ, M γ α * M' δ β * H p γ δ := by
    intro p
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ _ => by ring
  simp only [hkey]
  exact summable_sum fun δ _ => summable_sum fun γ _ => (hs γ δ).mul_left _

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

/-- `GG · A` grows polynomially if `A` decays in its first label. -/
theorem gg_mm_gd (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {A : α → β → T3} {B : β → γ → T3}
    (hA : GG w v A) (hB : GD z v (tp B)) : GG w z (mm A B) := by
  obtain ⟨K, C, hC, h1⟩ := hA
  obtain ⟨m, C', hC', h2⟩ := hB (K + 6)
  refine ⟨K + m, C * C' * IsWt.Z v, mul_nonneg (mul_nonneg hC hC') hv.Z_nonneg, fun a c => ?_⟩
  refine ((hv.sm_of (C := C * C' * (w a ^ K * z c ^ m)) fun b => ?_).2).trans ?_
  · have p6 := (hv.pow_pos b 6).le
    calc n3 (A a b * B b c) * v b ^ 6 ≤ n3 (A a b) * n3 (B b c) * v b ^ 6 := n3_mul3_le _ _ p6
      _ ≤ C * (w a ^ K * v b ^ K) * n3 (B b c) * v b ^ 6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1 a b) (n3_nonneg _)) p6
      _ = C * w a ^ K * (n3 (B b c) * v b ^ (K + 6)) := by ring
      _ ≤ C * w a ^ K * (C' * z c ^ m) :=
          mul_le_mul_of_nonneg_left (h2 c b) (mul_nonneg hC (hw.pow_pos a K).le)
      _ = C * C' * (w a ^ K * z c ^ m) := by ring
  · have e : w a ^ K * z c ^ m ≤ w a ^ (K + m) * z c ^ (K + m) :=
      mul_le_mul (hw.pow_le a (by omega)) (hz.pow_le c (by omega)) (hz.pow_pos c _).le (hw.pow_pos a _).le
    calc C * C' * (w a ^ K * z c ^ m) * IsWt.Z v = C * C' * IsWt.Z v * (w a ^ K * z c ^ m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e (mul_nonneg (mul_nonneg hC hC') hv.Z_nonneg)

/-- `DD · GG` decays in its first label. -/
theorem dd_mm_gg (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {A : α → β → T3} {B : β → γ → T3}
    (hA : DD w v A) (hB : GG v z B) : GD z w (tp (mm A B)) := by
  rw [tp_mm]; exact hB.tp.mm_dd hz hv hw hA.tp

theorem assoc_ggd (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) (hy : IsWt y) {A : α → β → T3} {B : β → γ → T3}
    {C : γ → δ → T3} (hA : GG w v A) (hB : GD z v (tp B)) (hC : LL z y C) : mm (mm A B) C = mm A (mm B C) :=
  mm_assoc_of fun a d => (trip_dlg hz hv (hC.col hy d) hB (hA.row hw a)).symm

/-- `tr(P(X(QY))) = tr((Q(YP))X)`. -/
theorem cyc4' (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) (hy : IsWt y) {P : α → β → T3} {X : β → γ → T3}
    {Q : γ → δ → T3} {Y : δ → α → T3} (hP : GG w v P) (hX : DD v z X) (hQ : GG z y Q) (hY : DD y w Y) :
    L P (mm X (mm Q Y)) = L (mm Q (mm Y P)) X := by
  rw [cyc4 hw hv hz hy hP hX hQ hY, ← assoc_dgd hy hw hv hz (hY.ll hy hw) hP (hX.ll hv hz)]
  unfold L
  rw [assoc_ggd hz hy hv hz hQ (dd_mm_gg hy hw hv hY hP) (hX.ll hv hz)]

/-- Products are linear in the second factor. -/
theorem mm_sum_right {ι : Type*} {A : α → β → T3} (s : Finset ι) (c : ι → T3) {X : ι → β → γ → T3}
    (hs : ∀ j ∈ s, ∀ a b, Sm fun k => A a k * X j k b) :
    (mm A fun a b => ∑ j ∈ s, c j * X j a b) = fun a b => ∑ j ∈ s, c j * mm A (X j) a b := by
  funext a b; unfold mm
  simp only [Finset.mul_sum]
  have hs' : ∀ j ∈ s, Sm fun k => A a k * (c j * X j k b) := fun j hj => by
    refine ((hs j hj a b).mul_left (c j)).congr fun k => ?_
    congr 1; ring
  rw [Summable.tsum_finsetSum fun j hj => (hs' j hj).summable]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← (hs j hj a b).summable.tsum_mul_left]
  exact tsum_congr fun k => by ring

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.VD.Ok

variable {F Gp : Type} {v : VD F Gp} {G : F → F → T3} {Nk : Gp → F → T3}

/-- The exchange of `Σ_c 𝒦_{ic}` with a trace. -/
theorem sum_K_H (h : v.Ok) (i : F) {Q : Gp → F → T3} (hQ : GG v.wG v.wF Q) :
    (Sm fun c => v.K i c * L Q (v.H c)) ∧ ∑' c, v.K i c * L Q (v.H c) = L Q (v.R i) := by
  obtain ⟨Kq, Cq, hCq, hq⟩ := hQ
  obtain ⟨m, C, hC, h1⟩ := h.D1_dec (Kq + 6)
  obtain ⟨C', hC', h2⟩ := (h.K_ll.row h.hF i) (m + 6)
  have hw := h.hF.prod (h.hG.prod h.hF)
  have hs : Sm fun p : F × (Gp × F) => v.K i p.1 * (Q p.2.1 p.2.2 * v.D1 p.2.2 p.1 p.2.1) := by
    refine (hw.sm_of (C := C' * (Cq * C)) fun p => ?_).1
    obtain ⟨c, ψ, a⟩ := p
    show n3 (v.K i c * (Q ψ a * v.D1 a c ψ)) * (v.wF c * (v.wG ψ * v.wF a)) ^ 6 ≤ _
    have p6 := (hw.pow_pos (c, ψ, a) 6).le
    have hm := h.hF.pow_pos c m
    have key : n3 (Q ψ a) * n3 (v.D1 a c ψ) * (v.wG ψ * v.wF a) ^ 6 ≤ Cq * (C * v.wF c ^ m) := by
      have p6' := ((h.hG.prod h.hF).pow_pos (ψ, a) 6).le
      calc _ ≤ Cq * (v.wG ψ ^ Kq * v.wF a ^ Kq) * n3 (v.D1 a c ψ) * (v.wG ψ * v.wF a) ^ 6 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hq ψ a) (n3_nonneg _)) p6'
        _ = Cq * (n3 (v.D1 a c ψ) * (v.wF a ^ (Kq + 6) * v.wG ψ ^ (Kq + 6))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h1 a c ψ) hCq
    calc n3 (v.K i c * (Q ψ a * v.D1 a c ψ)) * (v.wF c * (v.wG ψ * v.wF a)) ^ 6
        ≤ n3 (v.K i c) * (n3 (Q ψ a) * n3 (v.D1 a c ψ)) * (v.wF c * (v.wG ψ * v.wF a)) ^ 6 :=
          mul_le_mul_of_nonneg_right ((n3_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (n3_mul_le _ _) (n3_nonneg _))) p6
      _ = n3 (v.K i c) * v.wF c ^ 6 * (n3 (Q ψ a) * n3 (v.D1 a c ψ) * (v.wG ψ * v.wF a) ^ 6) := by ring
      _ ≤ n3 (v.K i c) * v.wF c ^ 6 * (Cq * (C * v.wF c ^ m)) :=
          mul_le_mul_of_nonneg_left key (mul_nonneg (n3_nonneg _) (h.hF.pow_pos c 6).le)
      _ = n3 (v.K i c) * v.wF c ^ (m + 6) * (Cq * C) := by ring
      _ ≤ C' * (Cq * C) := mul_le_mul_of_nonneg_right (h2 c) (mul_nonneg hCq hC)
  have hQ' : GG v.wG v.wF Q := ⟨Kq, Cq, hCq, hq⟩
  have e1 : ∀ c, v.K i c * L Q (v.H c) = ∑' p : Gp × F, v.K i c * (Q p.1 p.2 * v.D1 p.2 c p.1) := fun c => by
    rw [L_eq h.hG h.hF hQ' (h.H_dd c), ← (sm_tr h.hG h.hF hQ' (h.H_dd c)).summable.tsum_mul_left]
    rfl
  refine ⟨?_, ?_⟩
  · simp only [e1]; exact hs.iter
  · simp only [e1]
    rw [hs.tsum_comm (f := fun p : F × (Gp × F) => v.K i p.1 * (Q p.2.1 p.2.2 * v.D1 p.2.2 p.1 p.2.1)),
      L_eq h.hG h.hF hQ' (h.R_dd i)]
    refine tsum_congr fun p => ?_
    have hR : Sm fun c => v.K i c * v.D1 p.2 c p.1 := by
      refine summable_of_ne_finset_zero (s := v.supp p.1) fun c hc => ?_
      show n3 (v.K i c * v.D1 p.2 c p.1) = 0
      rw [h.D1_supp p.1 p.2 c hc, mul_zero, n3_zero]
    show _ = Q p.1 p.2 * ∑' c, v.K i c * v.D1 p.2 c p.1
    rw [← hR.summable.tsum_mul_left]
    exact tsum_congr fun c => by ring

end YMFlow.Lib.Ward.VD.Ok

namespace YMFlow.Lib.Ward.VD.IsP

variable {F Gp : Type} {v : VD F Gp} {G : F → F → T3} {Nk : Gp → F → T3}

/-- The sum `𝒦𝒴`. -/
theorem KY (h : v.Ok) (hp : v.IsP G Nk) (i : F) (φ : Gp) :
    (Sm fun j => v.K i j * v.Y G Nk j φ) ∧ ∑' j, v.K i j * v.Y G Nk j φ =
      L G (mm (v.R i) (mm Nk (v.B φ))) -
        (1 / 2 : ℝ) • ∑ k ∈ v.supp φ, v.K i k * L G (v.DD2 k φ) := by
  have hF := h.hF
  have hG := h.hG
  set Q := mm Nk (mm (v.B φ) G)
  have hQ : GG v.wG v.wF Q := gg_mm_gd hG hF hF hp.N_gg (dd_mm_gg hF hF hF (h.B_dd φ) hp.G_gg)
  have e1 : ∀ X, DD v.wF v.wG X → L G (mm X (mm Nk (v.B φ))) = L Q X := fun X hX =>
    cyc4' hF hF hG hF hp.G_gg hX hp.N_gg (h.B_dd φ)
  obtain ⟨s1, t1⟩ := h.sum_K_H i hQ
  have h0 : ∀ j ∉ v.supp φ, v.K i j * L G (v.DD2 j φ) = 0 := fun j hj => by
    have : v.DD2 j φ = fun _ _ => 0 := by funext a b; exact h.D2_supp φ a b j hj
    rw [this, L_zero, mul_zero]
  have s2 : Sm fun j => v.K i j * L G (v.DD2 j φ) :=
    summable_of_ne_finset_zero (s := v.supp φ) fun j hj => by
      show n3 (v.K i j * L G (v.DD2 j φ)) = 0
      rw [h0 j hj, n3_zero]
  have e2 : (fun j => v.K i j * v.Y G Nk j φ) =
      fun j => v.K i j * L Q (v.H j) - (1 / 2 : ℝ) • (v.K i j * L G (v.DD2 j φ)) := by
    funext j; unfold Y; rw [e1 _ (h.H_dd j), mul_sub, mul_smul_T3]
  rw [e2]
  refine ⟨s1.sub (s2.smul _), ?_⟩
  rw [s1.summable.tsum_sub (s2.smul _).summable, t1, e1 _ (h.R_dd i), s2.summable.tsum_const_smul,
    tsum_eq_sum h0]

/-- The terms with `𝒩`. -/
theorem T5_eq (h : v.Ok) (hp : v.IsP G Nk) (i : F) (φ : Gp) :
    L Nk (mm (v.D1 i) (mm Nk fun k ψ => ∑ j ∈ v.supp φ, v.D j φ * v.D1 j k ψ)) =
      L (mm v.D Nk) (mm (v.D1 i) (mm Nk (v.B φ))) + L Nk (mm (v.D1 i) (v.CC φ)) := by
  classical
  have hF := h.hF
  have hG := h.hG
  have hBD : DD v.wF v.wG (mm (v.B φ) v.D) := (h.B_dd φ).mm_ll hF hF hG h.D_ll
  have hDC : DD v.wF v.wG (mm v.D (v.CC φ)) := h.D_ll.mm_dd hF hG hG (h.C_dd φ)
  have hNB : GD v.wG v.wF (mm Nk (v.B φ)) := hp.N_gg.mm_dd hG hF hF (h.B_dd φ)
  have hENB : DD v.wF v.wF (mm (v.D1 i) (mm Nk (v.B φ))) := (h.E_dd i).mm_gd hF hG hF hNB
  have e0 : (fun k ψ => ∑ j ∈ v.supp φ, v.D j φ * v.D1 j k ψ) =
      fun k ψ => mm (v.B φ) v.D k ψ + mm v.D (v.CC φ) k ψ := by funext k ψ; exact h.Ephi φ ψ k
  have e1 : mm Nk (mm (v.B φ) v.D) = mm (mm Nk (v.B φ)) v.D :=
    (assoc_gdg hG hF hF hG hp.N_gg (h.B_dd φ) (h.D_ll.gg hF hG)).symm
  have e2 : mm Nk (mm v.D (v.CC φ)) = v.CC φ := by
    rw [← assoc_gld hG hF hG hG hp.N_gg h.D_ll ((h.C_dd φ).ll hG hG), hp.ND, mm_one_left]
  have e3 : mm (v.D1 i) (mm (mm Nk (v.B φ)) v.D) = mm (mm (v.D1 i) (mm Nk (v.B φ))) v.D :=
    (mm_assoc_of fun a d => trip_dlg hG hF ((h.E_dd i).row hF a) hNB
      ((h.D_ll.gg hF hG).col hG d)).symm
  rw [e0, mm_add_right (fun a c => sm_vg_vd hF (hp.N_gg.row hG a) (hBD.col hG c))
    (fun a c => sm_vg_vd hF (hp.N_gg.row hG a) (hDC.col hG c)), e1, e2, mm_add_right
    (fun a c => sm_vd_vg hG ((h.E_dd i).row hF a) (by
      have := (hp.N_gg.mm_dd hG hF hG hBD).gg hG hG
      rw [e1] at this; exact this.col hG c))
    (fun a c => sm_vd_vg hG ((h.E_dd i).row hF a) (((h.C_dd φ).gg hG hG).col hG c)), e3,
    L_add hG hF hp.N_gg (hENB.mm_ll hF hF hG h.D_ll) ((h.E_dd i).mm_dd hF hG hG (h.C_dd φ)), hp.L_ND h hENB]

/-- `tr(E(𝒩B)) = tr(𝒩(BE))`. -/
theorem ENB (h : v.Ok) (hp : v.IsP G Nk) (i : F) (φ : Gp) :
    tr (mm (v.D1 i) (mm Nk (v.B φ))) = L Nk (mm (v.B φ) (v.D1 i)) := by
  have hF := h.hF
  have hG := h.hG
  have hEN : GG v.wF v.wF (mm (v.D1 i) Nk) := ((h.E_dd i).ll hF hG).mm_gg hF hG hF hp.N_gg
  rw [← assoc_dgd hF hG hF hF ((h.E_dd i).ll hF hG) hp.N_gg ((h.B_dd φ).ll hF hF), tr_comm hF hF hEN (h.B_dd φ),
    ← assoc_gdg hF hF hG hF ((h.B_dd φ).gg hF hF) (h.E_dd i) hp.N_gg,
    L_comm hG hF hp.N_gg ((h.B_dd φ).mm_dd hF hF hG (h.E_dd i))]

/-- **`Σ𝒟 = 𝒦𝒴 - 𝔯_𝔭`.** -/
theorem ward2 (h : v.Ok) (hp : v.IsP G Nk) (i : F) (φ : Gp) :
    ∑ j ∈ v.supp φ, v.Sig G Nk i j * v.D j φ =
      ∑' j, v.K i j * v.Y G Nk j φ - ∑ k ∈ v.supp φ, v.P G Nk k * v.D1 i k φ := by
  have hF := h.hF
  have hG := h.hG
  have hSGS : ∀ j, DD v.wF v.wF (mm (v.S i) (mm G (v.S j))) := fun j =>
    (h.S_dd i).sandwich hF hF hF hF hp.G_gg (h.S_dd j)
  have hENE : ∀ j, DD v.wF v.wG (mm (v.D1 i) (mm Nk (v.D1 j))) := fun j =>
    (h.E_dd i).sandwich hF hG hF hG hp.N_gg (h.E_dd j)
  -- expand `Σ_{ij}`
  have e0 : ∀ j, v.Sig G Nk i j * v.D j φ = v.W2 i j * v.D j φ + (1 / 2 : ℝ) • (v.D j φ * L G (v.V4 i j)) -
      (1 / 2 : ℝ) • (v.D j φ * L G (mm (v.S i) (mm G (v.S j)))) - v.D j φ * L Nk (v.D2 i j) +
        v.D j φ * L Nk (mm (v.D1 i) (mm Nk (v.D1 j))) := fun j => by
    unfold Sig
    rw [add_mul, sub_mul, sub_mul, add_mul, smul_mul_T3, smul_mul_T3]
    simp only [mul_comm (v.D j φ)]
  -- the sums over `j` move inside the traces
  have m1 : ∀ (s : Finset F) (c : F → T3), (fun a b => ∑ j ∈ s, c j * mm (v.S i) (mm G (v.S j)) a b) =
      mm (v.S i) (mm G fun a b => ∑ j ∈ s, c j * v.S j a b) := by
    intro s c
    rw [mm_sum_right s c fun j _ a b => sm_vg_vd hF (hp.G_gg.row hF a) ((h.S_dd j).col hF b), mm_sum_right s c
      fun j _ a b => sm_vd_vg hF ((h.S_dd i).row hF a) (((hp.G_gg.mm_dd hF hF hF (h.S_dd j)).gg hF hF).col hF b)]
  have m2 : ∀ (s : Finset F) (c : F → T3), (fun a b => ∑ j ∈ s, c j * mm (v.D1 i) (mm Nk (v.D1 j)) a b) =
      mm (v.D1 i) (mm Nk fun a b => ∑ j ∈ s, c j * v.D1 j a b) := by
    intro s c
    rw [mm_sum_right s c fun j _ a b => sm_vg_vd hF (hp.N_gg.row hG a) ((h.E_dd j).col hG b), mm_sum_right s c
      fun j _ a b => sm_vd_vg hG ((h.E_dd i).row hF a) (((hp.N_gg.mm_dd hG hF hG (h.E_dd j)).gg hG hG).col hG b)]
  have hSB : DD v.wF v.wF (mm (v.S i) (v.B φ)) := (h.S_dd i).mm_dd hF hF hF (h.B_dd φ)
  have hKBi : DD v.wF v.wF (mm v.K (v.Bi i φ)) := h.K_ll.mm_dd hF hF hF (h.Bi_dd i φ)
  have hs1 : DD v.wF v.wF fun a b => ∑ k ∈ v.supp φ, v.D1 i k φ * v.S k a b :=
    DD.sum hF hF _ fun k _ => (h.S_dd k).mul _ hF hF
  have hs2 : DD v.wF v.wF fun a b => ∑ k ∈ v.supp φ, v.K i k * v.DD2 k φ a b :=
    DD.sum hF hF _ fun k _ => (h.DD2_dd k φ).mul _ hF hF
  -- the quartic term
  have t4 : (1 / 2 : ℝ) • L G (fun a b => ∑ j ∈ v.supp φ, v.D j φ * v.V4 i j a b) =
      -(L G (mm (v.S i) (v.B φ)) + (tr (v.Bi i φ) - L (mm v.D Nk) (v.Bi i φ)) +
        (1 / 2 : ℝ) • (∑ k ∈ v.supp φ, v.D1 i k φ * L G (v.S k) + ∑ k ∈ v.supp φ, v.K i k * L G (v.DD2 k φ))) := by
    have e1 : (fun a b => ∑ j ∈ v.supp φ, v.D j φ * v.V4 i j a b) = fun a b => -((mm (v.S i) (v.B φ) a b +
        mm (v.S i) (v.B φ) b a) + (mm v.K (v.Bi i φ) a b + mm v.K (v.Bi i φ) b a) +
        (∑ k ∈ v.supp φ, v.D1 i k φ * v.S k a b + ∑ k ∈ v.supp φ, v.K i k * v.DD2 k φ a b)) := by
      funext a b; exact h.Vphi i φ a b
    have l1 := L_add hF hF hp.G_gg ((hSB.add hF hF hSB.tp).add hF hF (hKBi.add hF hF hKBi.tp)) (hs1.add hF hF hs2)
    have l2 := L_add hF hF hp.G_gg (hSB.add hF hF hSB.tp) (hKBi.add hF hF hKBi.tp)
    have l3 := L_add hF hF hp.G_gg hs1 hs2
    have l4 := hp.half_sym h hSB
    rw [e1, L_neg]
    refine (congrArg (fun x => (1 / 2 : ℝ) • -x) (l1.trans (congrArg₂ (· + ·) l2 l3))).trans ?_
    show (1 / 2 : ℝ) • -(L G (fun a b => mm (v.S i) (v.B φ) a b + mm (v.S i) (v.B φ) b a) +
      L G (fun a b => mm v.K (v.Bi i φ) a b + mm v.K (v.Bi i φ) b a) + _) = _
    rw [smul_neg, smul_add, smul_add, l4]
    have e2 : (1 / 2 : ℝ) • L G (fun b a => mm v.K (v.Bi i φ) b a + mm v.K (v.Bi i φ) a b) =
        tr (v.Bi i φ) - L (mm v.D Nk) (v.Bi i φ) := by
      rw [← hp.L_GK h (h.Bi_dd i φ)]; exact hp.half_sym h hKBi
    rw [e2, contr hF hF _ _ hp.G_gg fun k _ => h.S_dd k, contr hF hF _ _ hp.G_gg fun k _ => h.DD2_dd k φ]
  -- the term with `𝒟_{ij}`
  have hBE : DD v.wF v.wG (mm (v.B φ) (v.D1 i)) := (h.B_dd φ).mm_dd hF hF hG (h.E_dd i)
  have hBiD : DD v.wF v.wG (mm (v.Bi i φ) v.D) := (h.Bi_dd i φ).mm_ll hF hF hG h.D_ll
  have hEC : DD v.wF v.wG (mm (v.D1 i) (v.CC φ)) := (h.E_dd i).mm_dd hF hG hG (h.C_dd φ)
  have hs3 : DD v.wF v.wG fun k ψ => ∑ j ∈ v.supp φ, v.D1 i j φ * v.D1 j k ψ :=
    DD.sum hF hG _ fun j _ => (h.E_dd j).mul _ hF hG
  have t2 : L Nk (fun k ψ => ∑ j ∈ v.supp φ, v.D j φ * v.D2 i j k ψ) =
      L Nk (mm (v.B φ) (v.D1 i)) + L (mm v.D Nk) (v.Bi i φ) + L Nk (mm (v.D1 i) (v.CC φ)) -
        ∑ j ∈ v.supp φ, v.D1 i j φ * L Nk (v.D1 j) := by
    have e1 : (fun k ψ => ∑ j ∈ v.supp φ, v.D j φ * v.D2 i j k ψ) = fun k ψ => mm (v.B φ) (v.D1 i) k ψ +
        mm (v.Bi i φ) v.D k ψ + mm (v.D1 i) (v.CC φ) k ψ - ∑ j ∈ v.supp φ, v.D1 i j φ * v.D1 j k ψ := by
      funext k ψ; exact h.E2phi i φ ψ k
    rw [e1, L_sub hG hF hp.N_gg ((hBE.add hF hG hBiD).add hF hG hEC) hs3,
      L_add hG hF hp.N_gg (hBE.add hF hG hBiD) hEC, L_add hG hF hp.N_gg hBE hBiD, hp.L_ND h (h.Bi_dd i φ),
      contr hG hF _ _ hp.N_gg fun j _ => h.E_dd j]
  -- the terms with `𝒲`
  have t1 : ∑ j ∈ v.supp φ, v.W2 i j * v.D j φ = tr (v.Bi i φ) - ∑ k ∈ v.supp φ, v.W1 k * v.D1 i k φ := by
    rw [tr_Bi h, ← h.H1, Finset.sum_add_distrib]; abel
  have tp' : ∑ k ∈ v.supp φ, v.P G Nk k * v.D1 i k φ = ∑ k ∈ v.supp φ, v.W1 k * v.D1 i k φ +
      (1 / 2 : ℝ) • ∑ k ∈ v.supp φ, v.D1 i k φ * L G (v.S k) - ∑ j ∈ v.supp φ, v.D1 i j φ * L Nk (v.D1 j) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold P; rw [sub_mul, add_mul, smul_mul_T3]; simp only [mul_comm (v.D1 i k φ)]
  simp only [e0]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, ← Finset.smul_sum, contr hF hF _ _ hp.G_gg fun j _ => h.V_dd i j,
    contr hF hF _ _ hp.G_gg fun j _ => hSGS j, contr hG hF _ _ hp.N_gg fun j _ => h.E2_dd i j,
    contr hG hF _ _ hp.N_gg fun j _ => hENE j, m1, m2, hp.T3_eq h, hp.T5_eq h, t4, t2, t1, tp',
    (hp.KY h i φ).2, hp.ENB h]
  module

end YMFlow.Lib.Ward.VD.IsP

namespace YMFlow.Lib.Ward

variable {α β γ δ ι κ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ} {ω : ι → ℝ} {ω' : κ → ℝ}

theorem L_add_left (hw : IsWt w) (hv : IsWt v) {P P' : α → β → T3} {X : β → α → T3} (hP : GG w v P)
    (hP' : GG w v P') (hX : DD v w X) : L (fun a b => P a b + P' a b) X = L P X + L P' X := by
  rw [L_eq hw hv hP hX, L_eq hw hv hP' hX, L_eq hw hv (hP.add hw hv hP') hX,
    ← (sm_tr hw hv hP hX).summable.tsum_add (sm_tr hw hv hP' hX).summable]
  exact tsum_congr fun p => add_mul _ _ _

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.GG

variable {α β γ δ ι κ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ} {ω : ι → ℝ} {ω' : κ → ℝ}

theorem neg {P : α → β → T3} (hP : GG w v P) : GG w v fun a b => -P a b := by
  have := hP.smul (-1); simpa only [neg_smul, one_smul] using this

end YMFlow.Lib.Ward.GG

namespace YMFlow.Lib.Ward.LL

variable {α β γ δ ι κ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ} {ω : ι → ℝ} {ω' : κ → ℝ}

theorem neg {P : α → β → T3} (hP : LL w v P) : LL w v fun a b => -P a b := by
  have := hP.smul (-1); simpa only [neg_smul, one_smul] using this

end YMFlow.Lib.Ward.LL

namespace YMFlow.Lib.Ward

variable {α β γ δ ι κ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ} {ω : ι → ℝ} {ω' : κ → ℝ}

theorem L_neg_left (P : α → β → T3) (X : β → α → T3) : L (fun a b => -P a b) X = -L P X := by
  unfold L tr mm
  simp only [neg_mul, tsum_neg]

/-- A family of decaying matrices with constants polynomial in the parameter. -/
def UD (ω : ι → ℝ) (w : α → ℝ) (v : β → ℝ) (X : ι → α → β → T3) : Prop :=
  ∀ K : ℕ, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i a b, n3 (X i a b) * (w a ^ K * v b ^ K) ≤ C * ω i ^ m

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.UD

variable {α β γ δ ι κ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ} {ω : ι → ℝ} {ω' : κ → ℝ}

theorem dd (hω : IsWt ω) {X : ι → α → β → T3} (h : UD ω w v X) (i : ι) : DD w v (X i) := fun K => by
  obtain ⟨m, C, hC, h1⟩ := h K
  exact ⟨C * ω i ^ m, mul_nonneg hC (hω.pow_pos i m).le, fun a b => h1 i a b⟩

theorem L_le (hω : IsWt ω) (hw : IsWt w) (hv : IsWt v) {P : α → β → T3} {X : ι → β → α → T3} (hP : GG w v P)
    (hX : UD ω v w X) : ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, n3 (L P (X i)) ≤ C * ω i ^ m := by
  have hP0 := hP
  obtain ⟨K, C, hC, h1⟩ := hP
  obtain ⟨m, C', hC', h2⟩ := hX (K + 6)
  have hwv := hw.prod hv
  refine ⟨m, C * C' * IsWt.Z (fun p : α × β => w p.1 * v p.2), mul_nonneg (mul_nonneg hC hC') hwv.Z_nonneg,
    fun i => ?_⟩
  rw [L_eq hw hv hP0 (hX.dd hω i)]
  refine ((hwv.sm_of (C := C * C' * ω i ^ m) fun p => ?_).2).trans (le_of_eq (by ring))
  have p6 := (hwv.pow_pos p 6).le
  calc n3 (P p.1 p.2 * X i p.2 p.1) * (w p.1 * v p.2) ^ 6 ≤ n3 (P p.1 p.2) * n3 (X i p.2 p.1) * (w p.1 * v p.2) ^ 6 :=
        n3_mul3_le _ _ p6
    _ ≤ C * (w p.1 ^ K * v p.2 ^ K) * n3 (X i p.2 p.1) * (w p.1 * v p.2) ^ 6 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1 _ _) (n3_nonneg _)) p6
    _ = C * (n3 (X i p.2 p.1) * (v p.2 ^ (K + 6) * w p.1 ^ (K + 6))) := by ring
    _ ≤ C * (C' * ω i ^ m) := mul_le_mul_of_nonneg_left (h2 _ _ _) hC
    _ = C * C' * ω i ^ m := by ring

/-- `X_i(QY_j)` is a family in `(i,j)`. -/
theorem sandwich (hω : IsWt ω) (hω' : IsWt ω') (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) (hy : IsWt y)
    {X : ι → α → β → T3} {Q : β → γ → T3} {Y : κ → γ → δ → T3} (hX : UD ω w v X) (hQ : GG v z Q)
    (hY : UD ω' z y Y) : UD (fun p : ι × κ => ω p.1 * ω' p.2) w y fun p => mm (X p.1) (mm Q (Y p.2)) := fun K => by
  obtain ⟨Kq, Cq, hCq, hq⟩ := hQ
  obtain ⟨m, C, hC, h1⟩ := hX (K + Kq + 6)
  obtain ⟨m', C', hC', h2⟩ := hY (K + Kq + 6)
  have hZ := hv.Z_nonneg
  have hZ' := hz.Z_nonneg
  refine ⟨m + m', C * (Cq * C' * IsWt.Z z) * IsWt.Z v, by positivity, fun p a d => ?_⟩
  obtain ⟨i, j⟩ := p
  have ha := hw.pow_pos a K
  have hd := hy.pow_pos d K
  have hi := hω.pow_pos i m
  have hj := hω'.pow_pos j m'
  -- the inner product
  have s1 : ∀ b, n3 (mm Q (Y j) b d) * y d ^ K ≤ Cq * C' * IsWt.Z z * (v b ^ Kq * ω' j ^ m') := fun b => by
    rw [← le_div_iff₀ hd]
    refine ((hz.sm_of (C := Cq * C' * (v b ^ Kq * ω' j ^ m') / y d ^ K) fun c => ?_).2).trans (le_of_eq (by ring))
    rw [le_div_iff₀ hd]
    have p6 := (hz.pow_pos c 6).le
    have hb := (hv.pow_pos b Kq).le
    calc n3 (Q b c * Y j c d) * z c ^ 6 * y d ^ K ≤ n3 (Q b c) * n3 (Y j c d) * z c ^ 6 * y d ^ K :=
          mul_le_mul_of_nonneg_right (n3_mul3_le _ _ p6) hd.le
      _ ≤ Cq * (v b ^ Kq * z c ^ Kq) * n3 (Y j c d) * z c ^ 6 * y d ^ K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hq b c)
            (n3_nonneg _)) p6) hd.le
      _ = Cq * v b ^ Kq * (n3 (Y j c d) * (z c ^ (Kq + 6) * y d ^ K)) := by ring
      _ ≤ Cq * v b ^ Kq * (n3 (Y j c d) * (z c ^ (K + Kq + 6) * y d ^ (K + Kq + 6))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul (hz.pow_le c (by omega))
            (hy.pow_le d (by omega)) hd.le (hz.pow_pos c _).le) (n3_nonneg _)) (mul_nonneg hCq hb)
      _ ≤ Cq * v b ^ Kq * (C' * ω' j ^ m') := mul_le_mul_of_nonneg_left (h2 _ _ _) (mul_nonneg hCq hb)
      _ = _ := by ring
  set C1 := Cq * C' * IsWt.Z z
  have hC1 : 0 ≤ C1 := by positivity
  have s2 : n3 (mm (X i) (mm Q (Y j)) a d) * (w a ^ K * y d ^ K) ≤
      C * C1 * IsWt.Z v * (ω i ^ m * ω' j ^ m') := by
    rw [← le_div_iff₀ (mul_pos ha hd)]
    refine ((hv.sm_of (C := C * C1 * (ω i ^ m * ω' j ^ m') / (w a ^ K * y d ^ K)) fun b => ?_).2).trans
      (le_of_eq (by ring))
    rw [le_div_iff₀ (mul_pos ha hd)]
    have p6 := (hv.pow_pos b 6).le
    calc n3 (X i a b * mm Q (Y j) b d) * v b ^ 6 * (w a ^ K * y d ^ K)
        ≤ n3 (X i a b) * n3 (mm Q (Y j) b d) * v b ^ 6 * (w a ^ K * y d ^ K) :=
          mul_le_mul_of_nonneg_right (n3_mul3_le _ _ p6) (mul_pos ha hd).le
      _ = n3 (X i a b) * v b ^ 6 * w a ^ K * (n3 (mm Q (Y j) b d) * y d ^ K) := by ring
      _ ≤ n3 (X i a b) * v b ^ 6 * w a ^ K * (C1 * (v b ^ Kq * ω' j ^ m')) :=
          mul_le_mul_of_nonneg_left (s1 b) (mul_nonneg (mul_nonneg (n3_nonneg _) p6) ha.le)
      _ = n3 (X i a b) * (w a ^ K * v b ^ (Kq + 6)) * (C1 * ω' j ^ m') := by ring
      _ ≤ n3 (X i a b) * (w a ^ (K + Kq + 6) * v b ^ (K + Kq + 6)) * (C1 * ω' j ^ m') :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul (hw.pow_le a (by omega))
            (hv.pow_le b (by omega)) (hv.pow_pos b _).le (hw.pow_pos a _).le) (n3_nonneg _))
            (mul_nonneg hC1 hj.le)
      _ ≤ C * ω i ^ m * (C1 * ω' j ^ m') := mul_le_mul_of_nonneg_right (h1 _ _ _) (mul_nonneg hC1 hj.le)
      _ = _ := by ring
  refine s2.trans ?_
  have e : ω i ^ m * ω' j ^ m' ≤ (ω i * ω' j) ^ (m + m') := by
    rw [mul_pow]
    exact mul_le_mul (hω.pow_le i (by omega)) (hω'.pow_le j (by omega)) hj.le (hω.pow_pos i _).le
  calc C * C1 * IsWt.Z v * (ω i ^ m * ω' j ^ m') ≤ C * C1 * IsWt.Z v * (ω i * ω' j) ^ (m + m') :=
        mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := rfl

end YMFlow.Lib.Ward.UD

namespace YMFlow.Lib.Ward.GG

variable {α β γ δ ι κ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ} {ω : ι → ℝ} {ω' : κ → ℝ}

/-- A bound by a power of the product of the weights is polynomial growth. -/
theorem of_prod {A : α → β → T3} {m : ℕ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ a b, n3 (A a b) ≤ C * (w a * v b) ^ m) :
    GG w v A := ⟨m, C, hC, fun a b => by rw [← mul_pow]; exact h a b⟩

theorem sub {A B : α → β → T3} (hw : IsWt w) (hv : IsWt v) (hA : GG w v A) (hB : GG w v B) :
    GG w v fun a b => A a b - B a b := by
  have := hA.add hw hv hB.neg; simpa only [← sub_eq_add_neg] using this

end YMFlow.Lib.Ward.GG

namespace YMFlow.Lib.Ward.VD

variable {F Gp : Type} {v : VD F Gp} {G : F → F → T3} {Nk : Gp → F → T3}

/-- `𝔟(ℳ)_j = Σ_{a,φ} 𝒟_a(j,φ)ℳ(φ,a)`. -/
def bM (v : VD F Gp) (M : Gp → F → T3) (j : F) : T3 := L M (v.H j)

end YMFlow.Lib.Ward.VD

namespace YMFlow.Lib.Ward.VD.IsP

variable {F Gp : Type} {v : VD F Gp} {G : F → F → T3} {Nk : Gp → F → T3}

/-- **The gauge variation of the tadpole.** -/
theorem var (h : v.Ok) (hp : v.IsP G Nk) {M : Gp → F → T3} (hM : GG v.wG v.wF M) (i : F) :
    v.P (fun a b => G a b - mm v.D M a b - mm v.D M b a) (fun φ a => Nk φ a + mm M v.K φ a) i =
      v.P G Nk i + ∑' j, v.K i j * v.bM M j := by
  have hF := h.hF
  have hG := h.hG
  have hDM : GG v.wF v.wF (mm v.D M) := h.D_ll.mm_gg hF hG hF hM
  have hMK : GG v.wG v.wF (mm M v.K) := hM.mm_ll hG hF hF h.K_ll
  have hS : tp (v.S i) = v.S i := by funext a b; exact h.S_symm' i b a
  have e1 : L (mm v.D M) (v.S i) = -(L M (v.R i) + L (mm M v.K) (v.D1 i)) := by
    rw [← cyc3 hF hF hG hM (h.S_dd i) h.D_ll, h.SD, L_neg,
      L_add hG hF hM (h.R_dd i) (h.K_ll.mm_dd hF hF hG (h.E_dd i)), cyc3' hG hF hF hM h.K_ll (h.E_dd i)]
  have e2 : L (tp (mm v.D M)) (v.S i) = L (mm v.D M) (v.S i) := by
    have := L_tp hF hF hDM (h.S_dd i); rwa [hS] at this
  have e3 : L (fun a b => G a b - mm v.D M a b - mm v.D M b a) (v.S i) =
      L G (v.S i) + (-L (mm v.D M) (v.S i) + -L (tp (mm v.D M)) (v.S i)) := by
    have a1 := L_add_left hF hF (hDM.neg) (hDM.tp.neg) (h.S_dd i)
    have a2 := L_add_left hF hF hp.G_gg (hDM.neg.add hF hF hDM.tp.neg) (h.S_dd i)
    rw [L_neg_left, L_neg_left] at a1
    rw [a1] at a2
    rw [← a2]
    congr 1
    funext a b; show _ = G a b + (-mm v.D M a b + -mm v.D M b a); abel
  unfold P
  rw [e3, L_add_left hG hF hp.N_gg hMK (h.E_dd i), e2, e1]
  show _ = _ + ∑' j, v.K i j * L M (v.H j)
  rw [(h.sum_K_H i hM).2]
  module

end YMFlow.Lib.Ward.VD.IsP

namespace YMFlow.Lib.Ward.VD

variable {F Gp : Type} {v : VD F Gp} {G : F → F → T3} {Nk : Gp → F → T3}

/-- The bounds with constants polynomial in the external labels. -/
structure Okb (v : VD F Gp) : Prop where
  S_ud : UD v.wF v.wF v.wF v.S
  V_ud : UD (fun p : F × F => v.wF p.1 * v.wF p.2) v.wF v.wF fun p => v.V4 p.1 p.2
  E_ud : UD v.wF v.wF v.wG v.D1
  B_ud : UD v.wG v.wF v.wF v.B
  H_ud : UD v.wF v.wF v.wG v.H
  E2_ud : UD (fun p : F × F => v.wF p.1 * v.wF p.2) v.wF v.wG fun p => v.D2 p.1 p.2
  DD2_ud : UD (fun p : F × Gp => v.wF p.1 * v.wG p.2) v.wF v.wF fun p => v.DD2 p.1 p.2
  W2_gg : GG v.wF v.wF v.W2

end YMFlow.Lib.Ward.VD

namespace YMFlow.Lib.Ward.VD.IsP

variable {F Gp : Type} {v : VD F Gp} {G : F → F → T3} {Nk : Gp → F → T3}

theorem Sig_gg (h : v.Ok) (hb : v.Okb) (hp : v.IsP G Nk) : GG v.wF v.wF (v.Sig G Nk) := by
  have hF := h.hF
  have hG := h.hG
  have hFF := hF.prod hF
  have g : ∀ {P : F → F → T3} {X : F × F → F → F → T3}, GG v.wF v.wF P →
      UD (fun p : F × F => v.wF p.1 * v.wF p.2) v.wF v.wF X → GG v.wF v.wF fun i j => L P (X (i, j)) := by
    intro P X hP hX
    obtain ⟨m, C, hC, h1⟩ := hX.L_le hFF hF hF hP
    exact GG.of_prod hC fun i j => h1 (i, j)
  have g' : ∀ {X : F × F → F → Gp → T3},
      UD (fun p : F × F => v.wF p.1 * v.wF p.2) v.wF v.wG X → GG v.wF v.wF fun i j => L Nk (X (i, j)) := by
    intro X hX
    obtain ⟨m, C, hC, h1⟩ := hX.L_le hFF hG hF hp.N_gg
    exact GG.of_prod hC fun i j => h1 (i, j)
  have t4 := (g hp.G_gg hb.V_ud).smul (1 / 2 : ℝ)
  have t3 := (g hp.G_gg (hb.S_ud.sandwich hF hF hF hF hF hF hp.G_gg hb.S_ud)).smul (1 / 2 : ℝ)
  have t2 := g' hb.E2_ud
  have t5 := g' (hb.E_ud.sandwich hF hF hF hG hF hG hp.N_gg hb.E_ud)
  exact (((hb.W2_gg.add hF hF t4).sub hF hF t3).sub hF hF t2).add hF hF t5

theorem Y_gg (h : v.Ok) (hb : v.Okb) (hp : v.IsP G Nk) : GG v.wF v.wG (v.Y G Nk) := by
  have hF := h.hF
  have hG := h.hG
  obtain ⟨m, C, hC, h1⟩ := (hb.H_ud.sandwich hF hG hF hG hF hF hp.N_gg hb.B_ud).L_le (hF.prod hG) hF hF hp.G_gg
  obtain ⟨m', C', hC', h2⟩ := hb.DD2_ud.L_le (hF.prod hG) hF hF hp.G_gg
  exact (GG.of_prod hC fun k φ => h1 (k, φ)).sub hF hG
    ((GG.of_prod (A := fun k φ => L G (v.DD2 k φ)) hC' fun k φ => h2 (k, φ)).smul (1 / 2 : ℝ))

end YMFlow.Lib.Ward.VD.IsP

namespace YMFlow.Lib.Ward

open Filter Topology
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem negLogHaar_line (H : HaarChart N) (X : Lie N) (t : ℝ) (e : Link ℤ) (Y : Lie N) (y : Fin 1 → ℝ) :
    negLogHaar H X t (0 + ∑ i, y i • atLink ((fun _ : Fin 1 => e) i) ((fun _ : Fin 1 => Y) i)) =
      logUpsilonNeg H (y 0 • matAct (Upsilon X t (ptR e.1) (midpt e)) Y) := by
  unfold negLogHaar
  rw [tsum_eq_single e]
  · simp [atLink, YMFlow.Lib.SUChart.matAct_smul]
  · intro f hf
    simp [atLink, hf, YMFlow.Lib.Misc.matAct_zero, logUpsilonNeg_zero]

theorem dirDeriv_negLogHaar (H : HaarChart N) (X : Lie N) (t : ℝ) (e : Link ℤ) (Y : Lie N) :
    dirDeriv (negLogHaar H X t) 0 (fun _ : Fin 1 => e) (fun _ => Y) = 0 := by
  unfold dirDeriv
  rw [iteratedFDeriv_one_apply]
  set v := matAct (Upsilon X t (ptR e.1) (midpt e)) Y
  have hfun : (fun y : Fin 1 → ℝ => negLogHaar H X t
      (0 + ∑ i, y i • atLink ((fun _ : Fin 1 => e) i) ((fun _ : Fin 1 => Y) i))) =
      fun y => logUpsilonNeg H (y 0 • v) := funext fun y => negLogHaar_line H X t e Y y
  rw [hfun]
  have hc : Continuous fun y : Fin 1 → ℝ => y 0 • v := (continuous_apply 0).smul continuous_const
  have hev : (fun y : Fin 1 → ℝ => logUpsilonNeg H (y 0 • v)) =ᶠ[𝓝 0]
      fun y => logUpsilonNeg H ((-y) 0 • v) := by
    have hm : (fun y : Fin 1 → ℝ => y 0 • v) ⁻¹' Metric.ball 0 H.r ∈ 𝓝 (0 : Fin 1 → ℝ) :=
      hc.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (0 : Lie N) H.r_pos)
    filter_upwards [hm] with y hy
    rw [Pi.neg_apply, neg_smul, logUpsilonNeg_neg H hy]
  rw [fderiv_eq_zero_of_even hev]
  rfl

theorem transDerivW_one (W : LocalTerms N c Cj) (X : Lie N) (t : ℝ)
    (hst : ∀ (e : Link ℤ) (Y : Lie N),
      HasDerivAt (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0)
    (e : Link ℤ) (Y : Lie N) : transDerivW W X t (fun _ : Fin 1 => e) (fun _ => Y) = 0 := by
  unfold transDerivW
  have h := YMFlow.Lib.Taylor.tsum_dD_one W X t hst e Y
  rw [← h]
  refine tsum_congr fun p => ?_
  rw [← YMFlow.Lib.Taylor.dD_ofFn_dirDeriv]
  rfl

/-- **`∂_i𝒲 = 0`** on one lattice (`𝒲 = W_{∞,1} - log 𝔥`), at every order. -/
theorem calWVert_one (W : LocalTerms N c Cj) (H : HaarChart N) (X : Lie N) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hst : ∀ t, |t| ≤ t₀ → ∀ (e : Link ℤ) (Y : Lie N),
      HasDerivAt (fun s : ℝ => W.diff (magField X t) (expMul (s • atLink e Y) (magField X t))) 0 0)
    (i : FLab N) (n : Fin 3) : calWVert W H X ![i] n = 0 := by
  unfold calWVert
  simp only [Matrix.cons_val_fin_one]
  have hev : (fun t => transDerivW W X t (fun _ : Fin 1 => i.1) (fun _ => lieBasis N i.2) +
      dirDeriv (negLogHaar H X t) 0 (fun _ : Fin 1 => i.1) (fun _ => lieBasis N i.2)) =ᶠ[𝓝 0] fun _ => 0 := by
    have hm : Set.Icc (-t₀) t₀ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) ht₀
    filter_upwards [hm] with t ht
    rw [transDerivW_one W X t (hst t (abs_le.2 ⟨ht.1, ht.2⟩)), dirDeriv_negLogHaar, add_zero]
  rw [YMFlow.Lib.Misc.taylorCoeff_congr hev, YMFlow.Lib.Taylor.taylorCoeff_zero_fun]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {α β γ δ ι : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

open Classical in
/-- An orthogonal matrix in the class `LL` whose columns have finite support. -/
structure Ort (w : α → ℝ) (U : α → α → T3) (su : α → Finset α) : Prop where
  ll : LL w w U
  l : mm (tp U) U = I3
  r : mm U (tp U) = I3
  supp : ∀ i i', i' ∉ su i → U i' i = 0

/-- `A'V = UA`. -/
def Itw (U : α → α → T3) (V : β → β → T3) (A' A : α → β → T3) : Prop := mm A' V = mm U A

/-- The contraction of the external index with a column of `U`. -/
def act (U : α → α → T3) (su : α → Finset α) (f : α → T3) : α → T3 := fun i => ∑ i' ∈ su i, U i' i * f i'

/-- The contraction of the external index of a family of matrices. -/
def cc (U : α → α → T3) (su : α → Finset α) (X : α → β → γ → T3) (i : α) : β → γ → T3 :=
  fun b c => ∑ i' ∈ su i, U i' i * X i' b c

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward

variable {α β γ δ ι : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}
variable {U : α → α → T3} {su : α → Finset α} {V : β → β → T3} {sv : β → Finset β} {W : γ → γ → T3}
  {sw : γ → Finset γ}

theorem cc_dd (hv : IsWt v) (hz : IsWt z) {X : α → β → γ → T3} (hX : ∀ i, DD v z (X i)) (i : α) :
    DD v z (cc U su X i) := DD.sum hv hz _ fun i' _ => (hX i').mul _ hv hz

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.Itw

variable {α β γ δ ι : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}
variable {U : α → α → T3} {su : α → Finset α} {V : β → β → T3} {sv : β → Finset β} {W : γ → γ → T3}
  {sw : γ → Finset γ}

theorem comp1 (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) (hU : Ort w U su) (hV : Ort v V sv) (hW : Ort z W sw)
    {A' A : α → β → T3} {B' B : β → γ → T3} (hA' : LL w v A') (hA : LL w v A) (hB' : GG v z B') (hB : GG v z B)
    (h1 : Itw U V A' A) (h2 : Itw V W B' B) : Itw U W (mm A' B') (mm A B) := by
  unfold Itw at *
  rw [assoc_dgd hw hv hz hz hA' hB' hW.ll, h2, ← assoc_dlg hw hv hv hz hA' hV.ll hB, h1,
    assoc_dlg hw hw hv hz hU.ll hA hB]

theorem comp2 (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) (hU : Ort w U su) (hV : Ort v V sv) (hW : Ort z W sw)
    {A' A : α → β → T3} {B' B : β → γ → T3} (hA' : GG w v A') (hA : GG w v A) (hB' : LL v z B') (hB : LL v z B)
    (h1 : Itw U V A' A) (h2 : Itw V W B' B) : Itw U W (mm A' B') (mm A B) := by
  unfold Itw at *
  rw [assoc_gld hw hv hz hz hA' hB' hW.ll, h2, ← assoc_gld hw hv hv hz hA' hV.ll hB, h1,
    assoc_dgd hw hw hv hz hU.ll hA hB]

/-- `A = UᵀA'V`. -/
theorem eq (hw : IsWt w) (hv : IsWt v) (hU : Ort w U su) {A' A : α → β → T3} (hA : GG w v A)
    (h : Itw U V A' A) : mm (YMFlow.Lib.Ward.tp U) (mm A' V) = A := by
  classical
  unfold Itw at h
  rw [h, ← assoc_dlg hw hw hw hv hU.ll.tp hU.ll hA, hU.l, mm_one_left]

theorem of_eq (hw : IsWt w) (hv : IsWt v) (hU : Ort w U su) (hV : Ort v V sv) {A' A : α → β → T3}
    (hA' : GG w v A') (h : mm (YMFlow.Lib.Ward.tp U) (mm A' V) = A) : Itw U V A' A := by
  classical
  unfold Itw
  rw [← h, ← assoc_dlg hw hw hw hv hU.ll hU.ll.tp (hA'.mm_ll hw hv hv hV.ll), hU.r, mm_one_left]

end YMFlow.Lib.Ward.Itw

namespace YMFlow.Lib.Ward

variable {α β γ δ ι : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}
variable {U : α → α → T3} {su : α → Finset α} {V : β → β → T3} {sv : β → Finset β} {W : γ → γ → T3}
  {sw : γ → Finset γ}

/-- **Invariance of the trace words.** -/
theorem L_inv (hw : IsWt w) (hv : IsWt v) (hU : Ort w U su) (hV : Ort v V sv) {G : α → β → T3} (hG : GG w v G)
    (hGi : Itw U V G G) {X' X : β → α → T3} (hX' : DD v w X') (hX : DD v w X) (h : Itw V U X' X) :
    L G X' = L G X := by
  have e1 : X' = mm (mm V X) (Ward.tp U) := by
    have h0 : mm (mm X' U) (Ward.tp U) = X' := by
      classical
      rw [assoc_dlg hv hw hw hw (hX'.ll hv hw) hU.ll (hU.ll.tp.gg hw hw), hU.r, mm_one_right]
    rw [← h0]; exact congrArg (fun Z => mm Z (Ward.tp U)) h
  have hVX : DD v w (mm V X) := hV.ll.mm_dd hv hv hw hX
  rw [e1, cyc3 hv hw hw hG hVX hU.ll.tp, cyc3' hw hv hv (hU.ll.tp.mm_gg hw hw hv hG) hV.ll hX,
    assoc_dgd hw hw hv hv hU.ll.tp hG hV.ll, Itw.eq hw hv hU hG hGi]

theorem act_L (hz : IsWt z) {P : γ → δ → T3} {X : α → δ → γ → T3} (hy : IsWt y) (hP : GG z y P)
    (hX : ∀ i, DD y z (X i)) (i : α) : act U su (fun i => L P (X i)) i = L P (cc U su X i) :=
  VD.contr hz hy _ _ hP fun i' _ => hX i'

theorem mm_cc_right {κ : Type} (P : κ → β → T3) {X : α → β → γ → T3}
    (hs : ∀ i a c, Sm fun k => P a k * X i k c) (i : α) :
    (mm P (cc U su X i)) = cc U su (fun i => mm P (X i)) i :=
  mm_sum_right _ _ fun j _ a b => hs j a b

theorem cc_tp (X : α → β → γ → T3) (i : α) : cc U su (fun i => tp (X i)) i = tp (cc U su X i) := rfl

theorem mm_cc_left {κ : Type} (P : γ → κ → T3) {X : α → β → γ → T3}
    (hs : ∀ i a c, Sm fun k => X i a k * P k c) (i : α) :
    (mm (cc U su X i) P) = cc U su (fun i => mm (X i) P) i := by
  have := mm_cc_right (U := U) (su := su) (tp P) (X := fun i => tp (X i))
    (fun i a c => by simpa only [mul_comm, Ward.tp] using hs i c a) i
  have h2 := congrArg tp this
  rw [cc_tp, ← tp_mm] at h2
  refine Eq.trans h2 ?_
  funext a b
  exact Finset.sum_congr rfl fun i' _ => by
    show _ * mm (tp P) (tp (X i')) b a = _
    rw [← tp_mm]; rfl

theorem act_add (f g : α → T3) (i : α) : act U su (fun i => f i + g i) i = act U su f i + act U su g i := by
  simp only [act, mul_add, Finset.sum_add_distrib]

theorem act_sub (f g : α → T3) (i : α) : act U su (fun i => f i - g i) i = act U su f i - act U su g i := by
  simp only [act, mul_sub, Finset.sum_sub_distrib]

theorem act_smul (r : ℝ) (f : α → T3) (i : α) : act U su (fun i => r • f i) i = r • act U su f i := by
  simp only [act, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => VD.mul_smul_T3 _ _ _

theorem act_eq (hU : ∀ i i', i' ∉ su i → U i' i = 0) (f : α → T3) (i : α) :
    act U su f i = ∑' i', tp U i i' * f i' :=
  (tsum_eq_sum fun i' hi' => by show U i' i * _ = 0; rw [hU i i' hi', zero_mul]).symm

/-- `(UᵀAV)_{ij}` as a double contraction. -/
theorem act_act (hU : ∀ i i', i' ∉ su i → U i' i = 0) (hV : ∀ i i', i' ∉ sv i → V i' i = 0) (A : α → β → T3)
    (i : α) (j : β) : act U su (fun i => act V sv (A i) j) i = mm (tp U) (mm A V) i j := by
  rw [act_eq hU]
  refine tsum_congr fun i' => congrArg _ ?_
  rw [act_eq hV]
  exact tsum_congr fun _ => mul_comm _ _

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.VD

variable {F Gp : Type}

/-- The covariance of the vertices under `U` (fields) and `V` (gauge parameters). -/
structure Cov (v : VD F Gp) (U : F → F → T3) (su : F → Finset F) (V : Gp → Gp → T3) (sv : Gp → Finset Gp) :
    Prop where
  hU : Ort v.wF U su
  hV : Ort v.wG V sv
  K : Itw U U v.K v.K
  D : Itw U V v.D v.D
  S : ∀ i, Itw U U (cc U su v.S i) (v.S i)
  V4 : ∀ i j, Itw U U (cc U su (fun i => cc U su (v.V4 i) j) i) (v.V4 i j)
  E : ∀ i, Itw U V (cc U su v.D1 i) (v.D1 i)
  B : ∀ φ, Itw U U (cc V sv v.B φ) (v.B φ)
  H : ∀ k, Itw U V (cc U su v.H k) (v.H k)
  E2 : ∀ i j, Itw U V (cc U su (fun i => cc U su (v.D2 i) j) i) (v.D2 i j)
  DD2 : ∀ k φ, Itw U U (cc U su (fun k => cc V sv (v.DD2 k) φ) k) (v.DD2 k φ)
  W1 : ∀ i, act U su v.W1 i = v.W1 i
  W2 : ∀ i j, act U su (fun i => act U su (v.W2 i) j) i = v.W2 i j

/-- The covariance of a pair. -/
structure CovP (U : F → F → T3) (V : Gp → Gp → T3) (G : F → F → T3) (Nk : Gp → F → T3) : Prop where
  G : Itw U U G G
  N : Itw V U Nk Nk

end YMFlow.Lib.Ward.VD

namespace YMFlow.Lib.Ward.VD.Cov

variable {F Gp : Type}
variable {v : VD F Gp} {G : F → F → T3} {Nk : Gp → F → T3} {U : F → F → T3} {su : F → Finset F}
  {V : Gp → Gp → T3} {sv : Gp → Finset Gp}

theorem P_inv (h : v.Ok) (hp : v.IsP G Nk) (hc : v.Cov U su V sv) (hcp : CovP U V G Nk) (i : F) :
    act U su (v.P G Nk) i = v.P G Nk i := by
  have hF := h.hF
  have hG := h.hG
  unfold P
  rw [act_sub, act_add, act_smul, hc.W1, act_L hF hF hp.G_gg h.S_dd, act_L hG hF hp.N_gg h.E_dd,
    L_inv hF hF hc.hU hc.hU hp.G_gg hcp.G (cc_dd hF hF h.S_dd i) (h.S_dd i) (hc.S i),
    L_inv hG hF hc.hV hc.hU hp.N_gg hcp.N (cc_dd hF hG h.E_dd i) (h.E_dd i) (hc.E i)]

end YMFlow.Lib.Ward.VD.Cov

namespace YMFlow.Lib.Ward.VD

variable {F Gp : Type}
variable {v : VD F Gp} {G : F → F → T3} {Nk : Gp → F → T3} {U : F → F → T3} {su : F → Finset F}
  {V : Gp → Gp → T3} {sv : Gp → Finset Gp}

/-- The double contraction of a four-word. -/
theorem act_word {α β γ δ ι κ : Type} {w : α → ℝ} {z : β → ℝ} {y : γ → ℝ} {x : δ → ℝ} (hw : IsWt w)
    (hz : IsWt z) (hy : IsWt y) (hx : IsWt x) {P : α → β → T3} {Q : γ → δ → T3} {X : ι → β → γ → T3}
    {Y : κ → δ → α → T3} (hP : GG w z P) (hQ : GG y x Q) (hX : ∀ i, DD z y (X i)) (hY : ∀ j, DD x w (Y j))
    (U : ι → ι → T3) (su : ι → Finset ι) (V : κ → κ → T3) (sv : κ → Finset κ) (i : ι) (j : κ) :
    act U su (fun i => act V sv (fun j => L P (mm (X i) (mm Q (Y j)))) j) i =
      L P (mm (cc U su X i) (mm Q (cc V sv Y j))) := by
  have s1 : ∀ i j, DD z w (mm (X i) (mm Q (Y j))) := fun i j => (hX i).sandwich hz hy hx hw hQ (hY j)
  have e1 : ∀ i, act V sv (fun j => L P (mm (X i) (mm Q (Y j)))) j = L P (mm (X i) (mm Q (cc V sv Y j))) := by
    intro i
    have q1 : (act V sv (fun j => L P (mm (X i) (mm Q (Y j)))) j) =
        L P (cc V sv (fun j => mm (X i) (mm Q (Y j))) j) := contr hw hz _ _ hP fun i' _ => s1 i i'
    rw [q1, mm_cc_right Q fun j a c => sm_vg_vd hx (hQ.row hy a) ((hY j).col hw c),
      mm_cc_right (X i) fun j a c => sm_vd_vg hy ((hX i).row hz a)
        (((hQ.mm_dd hy hx hw (hY j)).gg hw hy).col hw c)]
  have e2 : (fun i => act V sv (fun j => L P (mm (X i) (mm Q (Y j)))) j) =
      fun i => L P (mm (X i) (mm Q (cc V sv Y j))) := funext e1
  rw [e2]
  have hYj := cc_dd (U := V) (su := sv) hx hw hY j
  have q2 : act U su (fun i => L P (mm (X i) (mm Q (cc V sv Y j)))) i =
      L P (cc U su (fun i => mm (X i) (mm Q (cc V sv Y j))) i) :=
    contr hw hz _ _ hP fun i' _ => (hX i').sandwich hz hy hx hw hQ hYj
  rw [q2, mm_cc_left (mm Q (cc V sv Y j)) fun i a c => sm_vd_vg hy ((hX i).row hz a)
    (((hQ.mm_dd hy hx hw hYj).gg hw hy).col hw c)]

theorem act_L2 {α β ι κ : Type} {w : α → ℝ} {z : β → ℝ} (hw : IsWt w) (hz : IsWt z) {P : α → β → T3}
    {X : ι → κ → β → α → T3} (hP : GG w z P) (hX : ∀ i j, DD z w (X i j))
    (U : ι → ι → T3) (su : ι → Finset ι) (V : κ → κ → T3) (sv : κ → Finset κ) (i : ι) (j : κ) :
    act U su (fun i => act V sv (fun j => L P (X i j)) j) i =
      L P (cc U su (fun i => cc V sv (X i) j) i) := by
  have e1 : ∀ i, act V sv (fun j => L P (X i j)) j = L P (cc V sv (X i) j) := fun i =>
    contr hw hz _ _ hP fun j' _ => hX i j'
  have e2 : (fun i => act V sv (fun j => L P (X i j)) j) = fun i => L P (cc V sv (X i) j) := funext e1
  rw [e2]
  exact contr hw hz _ _ hP fun i' _ => cc_dd hz hw (hX i') j

end YMFlow.Lib.Ward.VD

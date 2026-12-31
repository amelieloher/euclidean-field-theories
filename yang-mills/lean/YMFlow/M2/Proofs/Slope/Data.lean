module

public import YMFlow.M2.Proofs.Slope.Sq
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Taylor.Taylor05
import YMFlow.Lib.Taylor.Taylor19
import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Torus.PJ2
import YMFlow.Lib.Torus.PJ3

/-!
# l.slope, helper: the data of `□` and of `∇^{(t)*}∇^{(t)}` (11:415-436)

The hypotheses `SqData` of the comparison with the model for the family `l = (X, η)`, `|X| = 1`, `0 < η ≤ 1`:
`boxData` (`□ = 𝒦 + ∇∇*`, `P° = -2 ad_X Ω`) and `ghData` (`∇*∇`, `P° = 0`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff ComplexOrder

namespace YMFlow.M2.Proofs.Slope

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- The parameters `(X, η)`. -/
abbrev Lam (N : ℕ) : Type := {p : Lie N × ℝ // ‖p.1‖ = 1 ∧ 0 < p.2 ∧ p.2 ≤ 1}

/-- `η`. -/
def eL (N : ℕ) (l : Lam N) : ℝ := l.1.2

theorem eL_ok (N : ℕ) : Lib.Torus.EOk (eL N) := fun l => l.2.2

/-! ## Products of `ad_X` with fixed symbols -/

section Lin

variable {ι κ : Type} [Fintype ι] [Fintype κ] {Λ : Type} {e : Λ → ℝ}

theorem os_lin (he : Lib.Torus.EOk e) {A : Λ → Matrix ι ι ℂ} {B : ℝ} (hA : ∀ l, Lib.Misc.mb (A l) ≤ B) {G : Lib.Torus.MF ι κ} (hG : Lib.Torus.Sm G) :
    Lib.Torus.OS e 1 0 (fun l k => A l * G k) ∧ Lib.Torus.OS e 1 1 fun l k => A l * G k - A l * G 0 := by
  have hc := Lib.Torus.OS.const (e := e) A hA 1
  have h := Lib.Torus.os_bdd1 (e := e) he (F := fun _ => G) (fun _ => hG) (Lib.Torus.os_fixed he hG 0).zero
    fun j => (Lib.Torus.os_fixed he (hG.deriv j) 0).zero
  refine ⟨(hc.mul he h.1).mono he (by norm_num), ((hc.mul he h.2).mono he (by norm_num)).congr fun l k => ?_⟩
  rw [Matrix.mul_sub]

/-- The function in `{f,g}_1`. -/
def G1 {κ' : Type} (f : Lib.Torus.MF ι κ) (g : Lib.Torus.MF κ κ') : Lib.Torus.MF ι κ' := fun k =>
  (-(1 / 2 : ℂ)) • (momDeriv f 0 k * momDeriv g 1 k + (-1 : ℂ) • (momDeriv f 1 k * momDeriv g 0 k))

/-- The function in `{f,g}_2`. -/
def G2 {κ' : Type} (f : Lib.Torus.MF ι κ) (g : Lib.Torus.MF κ κ') : Lib.Torus.MF ι κ' := fun k =>
  (1 / 8 : ℂ) • (momDeriv (momDeriv f 0) 0 k * momDeriv (momDeriv g 1) 1 k +
    momDeriv (momDeriv f 1) 1 k * momDeriv (momDeriv g 0) 0 k +
    (-2 : ℂ) • (momDeriv (momDeriv f 0) 1 k * momDeriv (momDeriv g 0) 1 k))

theorem moyal1_eq {κ' : Type} (A : Matrix ι ι ℝ) (f : Lib.Torus.MF ι κ) (g : Lib.Torus.MF κ κ') (k : Dir → ℝ) :
    moyal1 A f g k = A.map ((↑) : ℝ → ℂ) * G1 f g k := by
  rw [moyal1, adLeftC, G1, Matrix.mul_smul, neg_one_smul, ← sub_eq_add_neg]

theorem moyal2_eq {κ' : Type} (A : Matrix ι ι ℝ) (f : Lib.Torus.MF ι κ) (g : Lib.Torus.MF κ κ') (k : Dir → ℝ) :
    moyal2 A f g k = A.map ((↑) : ℝ → ℂ) * (A.map ((↑) : ℝ → ℂ) * G2 f g k) := by
  rw [moyal2, adLeftC, adLeftC, G2, Matrix.mul_smul, Matrix.mul_smul, neg_smul, ← sub_eq_add_neg, two_smul,
    two_smul]

omit [Fintype ι] in
theorem sm_G1 {κ' : Type} {f : Lib.Torus.MF ι κ} {g : Lib.Torus.MF κ κ'} (hf : Lib.Torus.Sm f) (hg : Lib.Torus.Sm g) : Lib.Torus.Sm (G1 f g) :=
  (((hf.deriv 0).mul (hg.deriv 1)).add (((hf.deriv 1).mul (hg.deriv 0)).smul _)).smul _

omit [Fintype ι] in
theorem sm_G2 {κ' : Type} {f : Lib.Torus.MF ι κ} {g : Lib.Torus.MF κ κ'} (hf : Lib.Torus.Sm f) (hg : Lib.Torus.Sm g) : Lib.Torus.Sm (G2 f g) :=
  (((((hf.deriv 0).deriv 0).mul ((hg.deriv 1).deriv 1)).add
    (((hf.deriv 1).deriv 1).mul ((hg.deriv 0).deriv 0))).add
      ((((hf.deriv 0).deriv 1).mul ((hg.deriv 0).deriv 1)).smul _)).smul _

end Lin

theorem ad_mN (N : ℕ) : ∃ B : ℝ, ∀ l : Lam N,
    Lib.Misc.mb ((M2.adCell l.1.1 1).map ((↑) : ℝ → ℂ)) ≤ B ∧ Lib.Misc.mb ((M2.adFun l.1.1 1).map ((↑) : ℝ → ℂ)) ≤ B := by
  obtain ⟨B, -, hB⟩ := Lib.Torus.normA_adIdx N
  refine ⟨max (Fintype.card (CellIdx 1 N) * (Fintype.card (CellIdx 1 N) * B))
    (Fintype.card (FunIdx 1 N) * (Fintype.card (FunIdx 1 N) * B)), fun l => ⟨?_, ?_⟩⟩
  · rw [Lib.Torus.mN_ad_eq]; exact (hB _ l.2.1 _ _ _ _).trans (le_max_left _ _)
  · rw [Lib.Torus.mN_ad_eq]; exact (hB _ l.2.1 _ _ _ _).trans (le_max_right _ _)

/-- `□`. -/
def boxT {c : ℝ} {Cj : ℕ → ℝ} (W0 : LocalAction N c Cj) (X : Lie N) : TKernel (CellIdx 1 N) (CellIdx 1 N) :=
  Kcoarse W0 X + (gradCoarse X).mul (gradCoarse X).adj

/-- `∇*∇`. -/
def ghT (X : Lie N) : TKernel (FunIdx 1 N) (FunIdx 1 N) := (gradCoarse X).adj.mul (gradCoarse X)

/-- `P° = -2 ad_X Ω` (11:436). -/
def PoC (N : ℕ) (l : Lam N) : Matrix (CellIdx 1 N) (CellIdx 1 N) ℂ :=
  (-2 : ℂ) • ((M2.adCell l.1.1 1).map ((↑) : ℝ → ℂ) * Om N)

/-- **The data of `□`.** -/
theorem boxData (K : Construction N ε) (hC : M2.Covariant.Stmt) (hKm : M2.KmAll.Stmt N ε K)
    (hO : M2.CovOps.Stmt N ε K) {q : ℕ} (hq : 1 ≤ q) (Fd : PertFlow K q) (l₀ : Lam N) :
    ∃ Bz D, SqData (eL N) (fun l => M2.adCell l.1.1 1) (PoC N) (fun l => boxT (Fd.Winf 0) l.1.1) Bz D := by
  obtain ⟨c₀, hc₀, H⟩ := hO q hq Fd
  obtain ⟨-, -, c, ν, C, -, -, -, -, -, ⟨Kinf, hKi⟩, ⟨Gi, hGi⟩, hbody⟩ := hKm
  have hb4 : ∀ k : Dir → ℝ, mnorm (Kinf.symbolK k - symbolK0 k) ≤ C * kEuc k ^ 4 := fun k =>
    ((hbody Kinf Gi hKi hGi).1.2.2.2.1 k).2.2
  have he := eL_ok N
  choose Kz hKz using fun l : Lam N => (H l.1.1 l.2.1).1.2.1
  choose Bz hBz hsym using fun l : Lam N => box_sym hC (Fd.Winf 0) l.1.1 (hKz l)
  obtain ⟨B, hB⟩ := ad_mN N
  have hA : ∀ l : Lam N, Lib.Misc.mb ((M2.adCell l.1.1 1).map ((↑) : ℝ → ℂ)) ≤ B := fun l => (hB l).1
  have hK0 : ∀ l k, tSymbol (Kz l) 0 k = Lib.Taylor.blk N (Kinf.symbolK k) := fun l k =>
    Kcoarse_symbol (Fd.Winf 0) l.1.1 Kinf (fun y y' a a' =>
      ((H l.1.1 l.2.1).2.2.2.2.2.2.2.2 Kinf hKi y y').2.1 a a') (hKz l) k
  have shH : Lib.Torus.Sm fun k => (hh N k).conjTranspose := (YMFlow.M2.Proofs.Slope.Sm.conjT sm_hh)
  have hDs : Lib.Torus.Sm (Dbox N Kinf) := by
    have h1 := ((Lib.Torus.sm_tSymbol hC (hKz l₀) 0).add (sm_hh.mul shH)).add ((sm_mS (ι := CellIdx 1 N) 0).smul (-1))
    have e : Dbox N Kinf = fun k => tSymbol (Kz l₀) 0 k + hh N k * (hh N k).conjTranspose +
        (-1 : ℂ) • mS (CellIdx 1 N) 0 k := by
      funext k
      rw [hK0, Dbox, neg_one_smul, ← sub_eq_add_neg]
    rw [e]; exact h1
  obtain ⟨o3, d1, d2⟩ := Lib.Torus.os3 (e := eL N) hDs (Dbox_bound Kinf hb4)
  obtain ⟨CK, -, hCK⟩ := Lib.Torus.Kcoarse_unif (Fd.Winf 0)
  have hc4 : 0 < Fd.c / 4 := by have := (Fd.Winf 0).c_pos; positivity
  have kb0 : ∀ n, Lib.Torus.Ord0 (eL N) 0 fun l => tSymbol (Kz l) n := fun n => Lib.Torus.ord0_of_entries fun i j =>
    ⟨CK * Lib.Series.sumS 0 (Fd.c / 4), fun l k _ => by
      rw [zpow_zero, mul_one]
      exact Lib.Torus.norm_tSymbol_le hc4 (hCK l.1.1 l.2.1 _ (hKz l)) n k i j⟩
  have kb1 : ∀ n j, Lib.Torus.Ord0 (eL N) 0 fun l => momDeriv (tSymbol (Kz l) n) j := fun n j => Lib.Torus.ord0_of_entries fun i i' =>
    ⟨CK * Lib.Series.sumS 1 (Fd.c / 4), fun l k _ => by
      rw [zpow_zero, mul_one]
      exact Lib.Torus.norm_momDeriv_tSymbol_le hc4 (hCK l.1.1 l.2.1 _ (hKz l)) n j k i i'⟩
  have k1 := Lib.Torus.os_bdd1 he (fun l => Lib.Torus.sm_tSymbol hC (hKz l) 1) (kb0 1) (kb1 1)
  have g1 := os_lin he hA (sm_G1 sm_hh shH)
  have hPo : ∀ l, tSymbol (Bz l) 1 0 = PoC N l := fun l => by
    have h1 := K1_zero (M2.adCell l.1.1 1) hDs d1 d2 (K0 := tSymbol (Kz l) 0) (K1 := tSymbol (Kz l) 1)
      (fun k => by rw [hK0, Dbox]; module) (Lib.Torus.sm_tSymbol hC (hKz l) 0) (Lib.Torus.sm_tSymbol hC (hKz l) 1)
      (ker_sym hC (Fd.Winf 0) l.1.1 (hKz l) (H l.1.1 l.2.1).2.2.2.2.1.2.2)
    rw [(hsym l 0).2.1, h1, moyal1_hh, PoC]
    module
  refine ⟨Bz, fun _ => Dbox N Kinf,
    { he := he, hAt := fun l => Lib.Taylor.adCell_transpose _ 1, hA := ⟨B, hA⟩, hPo := ?_, cov := hBz, sym := fun l k => ?_,
      hD := o3, hP1 := ?_, hP1o := ?_, hP2 := ?_, pos := ⟨c₀, hc₀, fun l k => ?_⟩ }⟩
  · refine ⟨2 * (B * Lib.Misc.mb (Om N)), fun l => ?_⟩
    rw [PoC, Lib.Torus.mN_smul]
    have := (Lib.Torus.mN_mul ((M2.adCell l.1.1 1).map ((↑) : ℝ → ℂ)) (Om N)).trans
      (mul_le_mul_of_nonneg_right (hA l) (Lib.Misc.mb_nonneg _))
    simpa using this
  · rw [(hsym l k).1, hK0, Dbox]; abel
  · refine (k1.1.add g1.1).congr fun l k => ?_
    rw [(hsym l k).2.1, moyal1_eq]
  · refine (k1.2.add g1.2).congr fun l k => ?_
    rw [← hPo l, (hsym l k).2.1, (hsym l 0).2.1, moyal1_eq, moyal1_eq]
    abel
  · have k2 : Lib.Torus.OS (eL N) 0 0 fun l => tSymbol (Kz l) 2 := ⟨fun l => Lib.Torus.sm_tSymbol hC (hKz l) 2, kb0 2⟩
    have hc := Lib.Torus.OS.const (e := eL N) (fun l : Lam N => (M2.adCell l.1.1 1).map ((↑) : ℝ → ℂ)) hA 0
    have g2 := (hc.mul he (hc.mul he (Lib.Torus.os_fixed he (sm_G2 (sm_hh (N := N)) shH) 0))).mono he
      (show (0 : ℤ) ≤ 0 + (0 + 0) by norm_num)
    refine (k2.add g2).congr fun l k => ?_
    rw [(hsym l k).2.2, moyal2_eq]
  · exact (H l.1.1 l.2.1).2.2.2.2.2.1 (Bz l) (hBz l) k

/-- `(|h|² - |k|²) 1`. -/
def Dgh (N : ℕ) : Lib.Torus.MF (FunIdx 1 N) (FunIdx 1 N) := fun k => ((M2.hSq k - Lib.Torus.jw 0 k ^ 2 : ℝ) : ℂ) • 1

/-- **The data of `∇*∇`.** -/
theorem ghData (hC : M2.Covariant.Stmt) :
    ∃ Bz D, SqData (eL N) (fun l => M2.adFun l.1.1 1) (fun _ => 0) (fun l => ghT l.1.1) Bz D := by
  have he := eL_ok N
  choose Bz hBz using fun l : Lam N => (Lib.Taylor.gradSq hC l.1.1).1
  have hsym := fun l : Lam N => (Lib.Taylor.gradSq hC l.1.1).2 (Bz l) (hBz l)
  obtain ⟨B, hB⟩ := ad_mN N
  have hDs : Lib.Torus.Sm (Dgh N) := by
    have h1 := ((YMFlow.M2.Proofs.Slope.Sm.conjT (sm_hh (N := N))).mul sm_hh).add ((sm_mS (ι := FunIdx 1 N) 0).smul (-1))
    have e : Dgh N = fun k => (hh N k).conjTranspose * hh N k + (-1 : ℂ) • mS (FunIdx 1 N) 0 k := by
      funext k
      simp only [hh]
      rw [Lib.Taylor.hcolH_mul_hcol, Dgh, mS]
      push_cast
      module
    rw [e]; exact h1
  have hb : ∀ a b : FunIdx 1 N, ∃ C : ℝ, ∀ k, ‖k‖ ≤ 19 → ‖Dgh N k a b‖ ≤ C * ‖k‖ ^ 3 := fun a b =>
    ⟨20, fun k _ => by
      rw [Dgh, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖(1 : Matrix (FunIdx 1 N) (FunIdx 1 N) ℂ) a b‖ ≤ 1 := by
        rw [Matrix.one_apply]; split_ifs <;> simp
      calc _ ≤ |M2.hSq k - Lib.Torus.jw 0 k ^ 2| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact hSq_sub_le k⟩
  have z0 : ∀ (n : ℕ) (p : ℤ), p ≤ 0 → Lib.Torus.OS (eL N) n p fun (_ : Lam N) (_ : Dir → ℝ) =>
      (0 : Matrix (FunIdx 1 N) (FunIdx 1 N) ℂ) := fun n p hp =>
    (Lib.Torus.OS.const (e := eL N) (fun _ : Lam N => (0 : Matrix (FunIdx 1 N) (FunIdx 1 N) ℂ))
      (fun _ => Lib.Torus.mN_zero.le) n).mono he hp
  have z1 : Lib.Torus.OS (eL N) 1 1 fun (_ : Lam N) (_ : Dir → ℝ) => (0 : Matrix (FunIdx 1 N) (FunIdx 1 N) ℂ) := by
    have := (Lib.Torus.os_bdd1 he (F := fun (_ : Lam N) (_ : Dir → ℝ) => (0 : Matrix (FunIdx 1 N) (FunIdx 1 N) ℂ))
      (fun _ => Lib.Torus.sm_const 0) (z0 0 0 le_rfl).zero fun j => by
        rw [Lib.Torus.momDeriv_const]; exact (z0 0 0 le_rfl).zero).2
    exact this.congr fun l k => by simp
  refine ⟨Bz, fun _ => Dgh N,
    { he := he, hAt := fun l => Lib.Taylor.adFun_transpose _ 1, hA := ⟨B, fun l => (hB l).2⟩, hPo := ⟨0, fun _ => Lib.Torus.mN_zero.le⟩,
      cov := hBz, sym := fun l k => ?_, hD := (Lib.Torus.os3 hDs hb).1,
      hP1 := (z0 1 0 le_rfl).congr fun l k => (hsym l k).2.1,
      hP1o := z1.congr fun l k => by rw [(hsym l k).2.1, sub_zero],
      hP2 := (z0 0 0 le_rfl).congr fun l k => (hsym l k).2.2, pos := ⟨1, one_pos, fun l k => ?_⟩ }⟩
  · rw [(hsym l k).1, mS, Dgh]
    push_cast
    module
  · rw [(hsym l k).1, one_mul, sub_self]
    exact Matrix.PosSemidef.zero

end YMFlow.M2.Proofs.Slope

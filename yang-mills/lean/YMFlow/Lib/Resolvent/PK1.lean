module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.M3.Statements.Frames
public import YMFlow.Lib.Taylor.Taylor22
public import YMFlow.Lib.Torus.Torus05

/-!
# YMFlow.Lib.Resolvent.PK1

Library subject `Resolvent`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Kernels.AlgK`
- `YMFlow.M3.Proofs.Kernels.ClInf2`
- `YMFlow.M3.Proofs.Kernels.Frames`
- `YMFlow.M3.Proofs.Kernels.Intw`
- `YMFlow.M3.Proofs.Kernels.KFrame`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

variable {N : ℕ} {S S' S'' S''' : Type}

/-- Finite columns. -/
def ColFin (C : TKer N S S') : Prop := ∀ z, ∃ V : Finset S, ∀ c v, v ∉ V → C c v z = 0

/-- Finite rows. -/
def RowFin (C : TKer N S S') : Prop := ∀ s, ∃ V : Finset S', ∀ c v, v ∉ V → C c s v = 0

lemma fin3_assoc (T : Fin 3 → Fin 3 → Fin 3 → LieEnd N) (n : Fin 3) :
    (∑ k : Fin 3, ∑ c : Fin 3, if (k : ℕ) + c = n then ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = k then T a b c else 0
      else 0) =
    ∑ a : Fin 3, ∑ l : Fin 3, if (a : ℕ) + l = n then ∑ b : Fin 3, ∑ c : Fin 3, if (b : ℕ) + c = l then T a b c else 0
      else 0 := by
  fin_cases n <;> simp [Fin.sum_univ_three] <;> abel

/-- A product with finitely many terms. -/
lemma mul_fin {F : TKer N S S'} {G : TKer N S' S''} {s : S} {s'' : S''} (U : Finset S')
    (hU : ∀ a b u, u ∉ U → F a s u * G b u s'' = 0) (n : Fin 3) :
    F.mul G n s s'' = ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = n then ∑ u ∈ U, F a s u * G b u s'' else 0 := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [tsum_eq_sum fun u hu => hU a b u hu]

/-- **Associativity** when the sums are finite. -/
theorem mul_assocF {A : TKer N S S'} {B : TKer N S' S''} {C : TKer N S'' S'''} (hC : ColFin C)
    (hAB : ∀ s v, ∃ U : Finset S', ∀ a b u, u ∉ U → A a s u * B b u v = 0) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  classical
  funext n s z
  obtain ⟨V, hV⟩ := hC z
  choose U hU using hAB s
  let W := V.biUnion U
  have hW : ∀ v ∈ V, ∀ a b u, u ∉ W → A a s u * B b u v = 0 := fun v hv a b u hu =>
    hU v a b u fun h => hu (Finset.mem_biUnion.2 ⟨v, hv, h⟩)
  have hBC : ∀ l u, B.mul C l u z = ∑ b : Fin 3, ∑ c : Fin 3, if (b : ℕ) + c = l then ∑ v ∈ V, B b u v * C c v z else 0 :=
    fun l u => mul_fin V (fun b c v hv => by rw [hV c v hv, mul_zero]) l
  have hAz : ∀ a l u, u ∉ W → A a s u * B.mul C l u z = 0 := fun a l u hu => by
    rw [hBC, Finset.mul_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun v hv => by rw [← mul_assoc, hW v hv a b u hu, zero_mul]
    · exact mul_zero _
  let T : Fin 3 → Fin 3 → Fin 3 → LieEnd N := fun a b c => ∑ v ∈ V, ∑ u ∈ W, A a s u * B b u v * C c v z
  have h1 : (A.mul B).mul C n s z = ∑ k : Fin 3, ∑ c : Fin 3, if (k : ℕ) + c = n then
      ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = k then T a b c else 0 else 0 := by
    rw [mul_fin V (fun b c v hv => by rw [hV c v hv, mul_zero])]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
    congr 1
    have : ∀ v ∈ V, A.mul B k s v * C c v z =
        ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = k then ∑ u ∈ W, A a s u * B b u v * C c v z else 0 := fun v hv => by
      rw [mul_fin W (hW v hv), Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ite_mul, zero_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rfl
    · exact Finset.sum_const_zero
  have h2 : A.mul (B.mul C) n s z = ∑ a : Fin 3, ∑ l : Fin 3, if (a : ℕ) + l = n then
      ∑ b : Fin 3, ∑ c : Fin 3, if (b : ℕ) + c = l then T a b c else 0 else 0 := by
    rw [mul_fin W (fun a l u hu => hAz a l u hu)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    congr 1
    have : ∀ u ∈ W, A a s u * B.mul C l u z =
        ∑ b : Fin 3, ∑ c : Fin 3, if (b : ℕ) + c = l then ∑ v ∈ V, A a s u * B b u v * C c v z else 0 := fun u _ => by
      rw [hBC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_ite, mul_zero, Finset.mul_sum]
      simp only [mul_assoc]
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · exact Finset.sum_comm
    · exact Finset.sum_const_zero
  rw [h1, h2, fin3_assoc]

lemma assoc_of_col {A : TKer N S S'} {B : TKer N S' S''} {C : TKer N S'' S'''} (hB : ColFin B) (hC : ColFin C) :
    (A.mul B).mul C = A.mul (B.mul C) :=
  mul_assocF hC fun _ v => (hB v).imp fun _ hU _ b u hu => by rw [hU b u hu, mul_zero]

lemma assoc_of_row {A : TKer N S S'} {B : TKer N S' S''} {C : TKer N S'' S'''} (hA : RowFin A) (hC : ColFin C) :
    (A.mul B).mul C = A.mul (B.mul C) :=
  mul_assocF hC fun s _ => (hA s).imp fun _ hU a _ u hu => by rw [hU a u hu, zero_mul]

lemma adj_one [DecidableEq S] : (TKer.one : TKer N S S).adj = TKer.one := by
  funext n s s'
  show (if n = 0 ∧ s' = s then (1 : LieEnd N) else 0).transpose = if n = 0 ∧ s = s' then 1 else 0
  simp only [eq_comm (a := s') (b := s)]
  split_ifs
  · exact Matrix.transpose_one
  · exact Matrix.transpose_zero

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.MulSummable

variable {N : ℕ} {S S' S'' S''' : Type}

lemma adj {F : TKer N S S'} {G : TKer N S' S''} (h : F.MulSummable G) :
    G.adj.MulSummable F.adj := fun a b s'' s α β => by
  refine (h b a s s'' β α).congr fun s' => ?_
  show _ = ((G a s' s'').transpose * (F b s s').transpose) α β
  rw [← Matrix.transpose_mul]; rfl

end YMFlow.Lib.Resolvent.MulSummable

namespace YMFlow.Lib.Resolvent

variable {N : ℕ} {S S' S'' S''' : Type}

lemma summable_of_col {F : TKer N S S'} {G : TKer N S' S''} (h : ColFin G) : F.MulSummable G := fun a b s s'' α β => by
  obtain ⟨V, hV⟩ := h s''
  exact summable_of_ne_finset_zero (s := V) fun u hu => by rw [hV b u hu, mul_zero]; rfl

lemma summable_of_row {F : TKer N S S'} {G : TKer N S' S''} (h : RowFin F) : F.MulSummable G := fun a b s s'' α β => by
  obtain ⟨V, hV⟩ := h s
  exact summable_of_ne_finset_zero (s := V) fun u hu => by rw [hV a u hu, zero_mul]; rfl

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.ColFin

variable {N : ℕ} {S S' S'' S''' : Type}

/-- A product of kernels with finite columns. -/
lemma mul {F : TKer N S S'} {G : TKer N S' S''} (hF : ColFin F) (hG : ColFin G) : ColFin (F.mul G) := by
  classical
  intro z
  obtain ⟨V, hV⟩ := hG z
  choose U hU using hF
  refine ⟨V.biUnion U, fun c v hv => ?_⟩
  rw [mul_fin V (fun a b u hu => by rw [hV b u hu, mul_zero])]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs
  · refine Finset.sum_eq_zero fun u hu => ?_
    rw [hU u a v fun h => hv (Finset.mem_biUnion.2 ⟨u, hu, h⟩), zero_mul]
  · rfl

end YMFlow.Lib.Resolvent.ColFin

namespace YMFlow.Lib.Resolvent

open Set
open scoped ContDiff

lemma sq_norm_le_esq (x : Dir → ℝ) : ‖x‖ ^ 2 ≤ esq x := by
  have h := YMFlow.Lib.Poly.norm_le_enorm4 x
  have h2 : enorm4 x ^ 2 = esq x := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [← h2]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem hasDerivAt_ex_entry' (A B : LieEnd N) (c t : ℝ) (a b : LieIdx N) :
    HasDerivAt (fun t => (B * YMFlow.Lib.SUChart.ex A (c * t)) a b) (c * (B * (A * YMFlow.Lib.SUChart.ex A (c * t))) a b) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A (c * t)
  have h2 := ((YMFlow.Lib.Taylor.entryL a b).hasFDerivAt.comp_hasDerivAt (c * t) (h.const_mul B)).scomp t
    ((hasDerivAt_id t).const_mul c)
  have h2' : HasDerivAt (fun t => (B * YMFlow.Lib.SUChart.ex A (c * t)) a b) ((c * 1) • ((B * (A * YMFlow.Lib.SUChart.ex A (c * t))) a b)) t := h2
  simpa only [mul_one, smul_eq_mul] using h2'

theorem iteratedDeriv_ex_entry (A : LieEnd N) (c : ℝ) (a b : LieIdx N) (k : ℕ) :
    iteratedDeriv k (fun t => YMFlow.Lib.SUChart.ex A (c * t) a b) = fun t => ((c ^ k • A ^ k) * YMFlow.Lib.SUChart.ex A (c * t)) a b := by
  induction k with
  | zero => funext t; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [(hasDerivAt_ex_entry' A (c ^ k • A ^ k) c t a b).deriv]
    rw [pow_succ, pow_succ, smul_mul_assoc, smul_mul_assoc, mul_assoc]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring

/-- `[t^k] exp(ctA) = (c^k/k!) A^k`. -/
theorem tcM_ex (A : LieEnd N) (c : ℝ) (k : ℕ) :
    YMFlow.Lib.Taylor.tcM_Scaling k (fun t => YMFlow.Lib.SUChart.ex A (c * t)) = (c ^ k / k.factorial) • A ^ k := by
  funext a b
  simp only [YMFlow.Lib.Taylor.tcM_Scaling, taylorCoeff, iteratedDeriv_ex_entry, mul_zero, YMFlow.Lib.SUChart.ex_zero, mul_one, Matrix.smul_apply,
    smul_eq_mul]
  ring

theorem tcM_Upsilon (X : Lie N) (x y : Dir → ℝ) (k : ℕ) :
    YMFlow.Lib.Taylor.tcM_Scaling k (fun t => Upsilon X t x y) = (YMFlow.Lib.Misc.kU x y ^ k / k.factorial) • adMat X ^ k := by
  simp only [YMFlow.Lib.SUChart.Upsilon_eq]
  exact tcM_ex _ _ k

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}
variable {S S' S'' : Type}

/-- The value in transport frames `Σ_{n≤2} tⁿ f_n` of coefficients `f_n`. -/
def frameFun (f : ℕ → S → S' → LieEnd N) : ℝ → S → S' → LieEnd N :=
  fun t s s' => ∑ n ∈ Finset.range 3, t ^ n • f n s s'

/-- The kernel with the frame coefficients `f`. -/
def frameK (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (f : ℕ → S → S' → LieEnd N) : TKer N S S' :=
  TKer.ofFrame X dS dS' (frameFun f)

theorem smM_pow_smul' {ι κ : Type} (m : ℕ) (M : Matrix ι κ ℝ) : YMFlow.Lib.Taylor.SmM (fun t : ℝ => t ^ m • M) :=
  fun a c => by simp only [Matrix.smul_apply, smul_eq_mul]; fun_prop

theorem tcM_pow_smul' {ι κ : Type} (k m : ℕ) (M : Matrix ι κ ℝ) :
    YMFlow.Lib.Taylor.tcM_Scaling k (fun t : ℝ => t ^ m • M) = if k = m then M else 0 := by
  funext a c
  simp only [YMFlow.Lib.Taylor.tcM_Scaling, Matrix.smul_apply, smul_eq_mul]
  rw [YMFlow.Lib.Taylor.taylorCoeff_pow_mul]
  split_ifs <;> rfl

theorem smM_frameFun (f : ℕ → S → S' → LieEnd N) (s : S) (s' : S') : YMFlow.Lib.Taylor.SmM (fun t => frameFun f t s s') :=
  YMFlow.Lib.Taylor.SmM.sum _ fun n => smM_pow_smul' n _

theorem tcM_sum' {ι κ ν : Type} (s : Finset ν) {M : ν → ℝ → Matrix ι κ ℝ} (h : ∀ i, YMFlow.Lib.Taylor.SmM (M i)) {n : ℕ}
    (hn : n ≤ 2) : YMFlow.Lib.Taylor.tcM_Scaling n (fun t => ∑ i ∈ s, M i t) = ∑ i ∈ s, YMFlow.Lib.Taylor.tcM_Scaling n (M i) := by
  funext a c
  simp only [YMFlow.Lib.Taylor.tcM_Scaling, Matrix.sum_apply]
  exact YMFlow.Lib.Taylor.taylorCoeff_sum s (fun i => h i a c) hn

theorem tcM_frameFun (f : ℕ → S → S' → LieEnd N) (s : S) (s' : S') {k : ℕ} (hk : k ≤ 2) :
    YMFlow.Lib.Taylor.tcM_Scaling k (fun t => frameFun f t s s') = f k s s' := by
  simp only [frameFun]
  rw [tcM_sum' _ (fun n => smM_pow_smul' n _) hk]
  simp only [tcM_pow_smul']
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  rw [if_pos (by omega)]

/-- **The coefficients of `frameK f`.** -/
theorem frameK_apply (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (f : ℕ → S → S' → LieEnd N) (n : Fin 3)
    (s : S) (s' : S') :
    frameK X dS dS' f n s s' = ∑ k ∈ Finset.range (n + 1),
      (YMFlow.Lib.Misc.kU (dS.pos s) (dS'.pos s') ^ k / k.factorial) • adMat X ^ k * f (n - k) s s' := by
  have hn : (n : ℕ) ≤ 2 := by omega
  rw [frameK, YMFlow.Lib.Taylor.ofFrame_apply, YMFlow.Lib.Taylor.tcM_mul_Scaling (YMFlow.Lib.Taylor.smM_Upsilon X _ _) (smM_frameFun f s s') hn]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [tcM_Upsilon, tcM_frameFun f s s' (by omega)]

theorem eq_frameK (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') :
    F = frameK X dS dS' (YMFlow.Lib.Taylor.fc X dS dS' F) := by
  funext n s s'
  have hn : (n : ℕ) ≤ 2 := by omega
  rw [frameK, YMFlow.Lib.Taylor.ofFrame_apply, ← YMFlow.Lib.Taylor.tcM_eval_Scaling F s s' n]
  have h1 : YMFlow.Lib.Taylor.tcM_Scaling n (fun t => F.eval t s s') =
      YMFlow.Lib.Taylor.tcM_Scaling n (fun t => Upsilon X t (dS.pos s) (dS'.pos s') * F.frame X dS dS' t s s') := by
    congr 1
    funext t
    simp only [TKer.frame, ← mul_assoc, YMFlow.Lib.SUChart.Upsilon_inv, one_mul]
  rw [h1]
  exact YMFlow.Lib.Taylor.tcM_mul_congr_right (YMFlow.Lib.Taylor.smM_Upsilon X _ _) (YMFlow.Lib.Taylor.smM_frame X dS dS' F s s') (smM_frameFun _ s s') hn
    fun k hk => by rw [tcM_frameFun _ s s' (hk.trans hn)]; rfl

/-- The area term `w = YMFlow.Lib.Misc.kU(x,y) + YMFlow.Lib.Misc.kU(y,z) - YMFlow.Lib.Misc.kU(x,z)` (e.area). -/
def wA (x y z : Dir → ℝ) : ℝ := YMFlow.Lib.Misc.kU x y + YMFlow.Lib.Misc.kU y z - YMFlow.Lib.Misc.kU x z

/-- The term of the magnetic convolution at the middle site `s'`, coefficient `m`. -/
def convTerm (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (dS'' : SiteData S'')
    (f : ℕ → S → S' → LieEnd N) (g : ℕ → S' → S'' → LieEnd N) (m : ℕ) (s : S) (s' : S') (s'' : S'') :
    LieEnd N :=
  ∑ e ∈ Finset.range (m + 1), (wA (dS.pos s) (dS'.pos s') (dS''.pos s'') ^ e / e.factorial) • adMat X ^ e *
    ∑ a ∈ Finset.range (m - e + 1), f a s s' * g (m - e - a) s' s''

/-- **The magnetic convolution of frame coefficients** (B:111). -/
def conv (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (dS'' : SiteData S'')
    (f : ℕ → S → S' → LieEnd N) (g : ℕ → S' → S'' → LieEnd N) (m : ℕ) (s : S) (s'' : S'') : LieEnd N :=
  ∑' s' : S', convTerm X dS dS' dS'' f g m s s' s''

theorem sum_fin3_ite {M : Type} [Semiring M] {n : ℕ} (hn : n ≤ 2) (u v : ℕ → M) :
    (∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = n then u a * v b else 0) =
      ∑ k ∈ Finset.range (n + 1), u k * v (n - k) := by
  interval_cases n <;> simp [Fin.sum_univ_three, Finset.sum_range_succ]

theorem commute_frameFun {X : Lie N} {f : ℕ → S → S' → LieEnd N} (hf : ∀ k s s', Commute (f k s s') (adMat X))
    (t : ℝ) (s : S) (s' : S') : Commute (frameFun f t s s') (adMat X) := by
  simp only [frameFun]
  exact Commute.sum_left _ _ _ fun n _ => (hf n s s').smul_left _

theorem tcM_ex_mul {ι : Type} (A : LieEnd N) (c : ℝ) {M : ℝ → Matrix (LieIdx N) ι ℝ} (hM : YMFlow.Lib.Taylor.SmM M) {m : ℕ}
    (hm : m ≤ 2) : YMFlow.Lib.Taylor.tcM_Scaling m (fun t => YMFlow.Lib.SUChart.ex A (c * t) * M t) =
      ∑ e ∈ Finset.range (m + 1), (c ^ e / e.factorial) • A ^ e * YMFlow.Lib.Taylor.tcM_Scaling (m - e) M := by
  rw [YMFlow.Lib.Taylor.tcM_mul_Scaling (YMFlow.Lib.Taylor.smM_ex A c) hM hm]
  simp only [tcM_ex]

/-- The coefficient `m` of `exp(wtA) Fr Gr` is the term of the convolution. -/
theorem tcM_conv_term (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (dS'' : SiteData S'')
    (f : ℕ → S → S' → LieEnd N) (g : ℕ → S' → S'' → LieEnd N) {m : ℕ} (hm : m ≤ 2) (s : S) (s' : S')
    (s'' : S'') :
    YMFlow.Lib.Taylor.tcM_Scaling m (fun t => YMFlow.Lib.SUChart.ex (adMat X) (wA (dS.pos s) (dS'.pos s') (dS''.pos s'') * t) *
      (frameFun f t s s' * frameFun g t s' s'')) = convTerm X dS dS' dS'' f g m s s' s'' := by
  rw [tcM_ex_mul _ _ ((smM_frameFun f s s').mul (smM_frameFun g s' s'')) hm]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' : m - e ≤ 2 := by omega
  rw [YMFlow.Lib.Taylor.tcM_mul_Scaling (smM_frameFun f s s') (smM_frameFun g s' s'') he']
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ 2 := by have := Finset.mem_range.mp ha; omega
  rw [tcM_frameFun f s s' ha', tcM_frameFun g s' s'' (by omega)]

/-- **The coefficient `n` of a product at one middle site.** -/
theorem mul_term {X : Lie N} (dS : SiteData S) (dS' : SiteData S') (dS'' : SiteData S'')
    {f : ℕ → S → S' → LieEnd N} {g : ℕ → S' → S'' → LieEnd N} (hf : ∀ k s s', Commute (f k s s') (adMat X))
    {n : ℕ} (hn : n ≤ 2) (s : S) (s' : S') (s'' : S'') :
    (∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = n then
        frameK X dS dS' f a s s' * frameK X dS' dS'' g b s' s'' else 0) =
      ∑ k ∈ Finset.range (n + 1), (YMFlow.Lib.Misc.kU (dS.pos s) (dS''.pos s'') ^ k / k.factorial) • adMat X ^ k *
        convTerm X dS dS' dS'' f g (n - k) s s' s'' := by
  set x := dS.pos s
  set y := dS'.pos s'
  set z := dS''.pos s''
  set A := adMat X
  have hF : ∀ a : Fin 3, frameK X dS dS' f a s s' = YMFlow.Lib.Taylor.tcM_Scaling a (fun t => Upsilon X t x y * frameFun f t s s') :=
    fun a => rfl
  have hJ : ∀ b : Fin 3, frameK X dS' dS'' g b s' s'' =
      YMFlow.Lib.Taylor.tcM_Scaling b (fun t => Upsilon X t y z * frameFun g t s' s'') := fun b => rfl
  simp only [hF, hJ]
  rw [sum_fin3_ite hn (fun k => YMFlow.Lib.Taylor.tcM_Scaling k (fun t => Upsilon X t x y * frameFun f t s s'))
    (fun k => YMFlow.Lib.Taylor.tcM_Scaling k (fun t => Upsilon X t y z * frameFun g t s' s''))]
  rw [← YMFlow.Lib.Taylor.tcM_mul_Scaling ((YMFlow.Lib.Taylor.smM_Upsilon X x y).mul (smM_frameFun f s s')) ((YMFlow.Lib.Taylor.smM_Upsilon X y z).mul
    (smM_frameFun g s' s'')) hn]
  have h1 : ∀ t, Upsilon X t x y * frameFun f t s s' * (Upsilon X t y z * frameFun g t s' s'') =
      Upsilon X t x z * (YMFlow.Lib.SUChart.ex A (wA x y z * t) * (frameFun f t s s' * frameFun g t s' s'')) := by
    intro t
    have hc : Commute (frameFun f t s s') (Upsilon X t y z) :=
      YMFlow.Lib.Torus.commute_Upsilon (commute_frameFun hf t s s') t y z
    have e1 : Upsilon X t x y * Upsilon X t y z = Upsilon X t x z * YMFlow.Lib.SUChart.ex A (wA x y z * t) := by
      rw [YMFlow.Lib.SUChart.Upsilon_eq, YMFlow.Lib.SUChart.Upsilon_eq, YMFlow.Lib.SUChart.Upsilon_eq, ← YMFlow.Lib.SUChart.ex_add, ← YMFlow.Lib.SUChart.ex_add]
      congr 1
      simp only [wA]
      ring
    rw [show Upsilon X t x y * frameFun f t s s' * (Upsilon X t y z * frameFun g t s' s'') =
      Upsilon X t x y * (frameFun f t s s' * Upsilon X t y z) * frameFun g t s' s'' by simp only [mul_assoc],
      hc.eq, show Upsilon X t x y * (Upsilon X t y z * frameFun f t s s') * frameFun g t s' s'' =
      (Upsilon X t x y * Upsilon X t y z) * (frameFun f t s s' * frameFun g t s' s'') by simp only [mul_assoc],
      e1, mul_assoc]
  simp only [h1]
  rw [YMFlow.Lib.Taylor.tcM_mul_Scaling (YMFlow.Lib.Taylor.smM_Upsilon X x z) ((YMFlow.Lib.Taylor.smM_ex A _).mul ((smM_frameFun f s s').mul (smM_frameFun g s' s''))) hn]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [tcM_Upsilon, tcM_conv_term X dS dS' dS'' f g (by omega) s s' s'']

theorem abs_kU_le (x y : Dir → ℝ) : |YMFlow.Lib.Misc.kU x y| ≤ ((1 + ‖x‖) * (1 + ‖y‖)) ^ 2 := by
  have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
  have h2 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0
  have h3 : |y 1| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 1
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have e1 : |x 0 + y 0| ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
    refine (abs_add_le _ _).trans ?_
    nlinarith
  have e2 : |y 1 - x 1| ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
    refine (abs_sub _ _).trans ?_
    nlinarith
  simp only [YMFlow.Lib.Misc.kU, abs_mul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
  nlinarith [abs_nonneg (x 0 + y 0), abs_nonneg (y 1 - x 1)]

theorem abs_wA_le (x y z : Dir → ℝ) :
    |wA x y z| ≤ 3 * ((1 + ‖x‖) * (1 + ‖z‖)) ^ 2 * (1 + ‖y‖) ^ 2 := by
  have hx : 1 ≤ 1 + ‖x‖ := by have := norm_nonneg x; linarith
  have hy : 1 ≤ 1 + ‖y‖ := by have := norm_nonneg y; linarith
  have hz : 1 ≤ 1 + ‖z‖ := by have := norm_nonneg z; linarith
  have a1 := abs_kU_le x y
  have a2 := abs_kU_le y z
  have a3 := abs_kU_le x z
  have b1 : ((1 + ‖x‖) * (1 + ‖y‖)) ^ 2 ≤ ((1 + ‖x‖) * (1 + ‖z‖)) ^ 2 * (1 + ‖y‖) ^ 2 := by
    rw [mul_pow, mul_pow]
    have : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := one_le_pow₀ hz
    nlinarith [pow_pos (by linarith : (0 : ℝ) < 1 + ‖x‖) 2, pow_pos (by linarith : (0 : ℝ) < 1 + ‖y‖) 2]
  have b2 : ((1 + ‖y‖) * (1 + ‖z‖)) ^ 2 ≤ ((1 + ‖x‖) * (1 + ‖z‖)) ^ 2 * (1 + ‖y‖) ^ 2 := by
    rw [mul_pow, mul_pow]
    have : (1 : ℝ) ≤ (1 + ‖x‖) ^ 2 := one_le_pow₀ hx
    nlinarith [pow_pos (by linarith : (0 : ℝ) < 1 + ‖z‖) 2, pow_pos (by linarith : (0 : ℝ) < 1 + ‖y‖) 2]
  have b3 : ((1 + ‖x‖) * (1 + ‖z‖)) ^ 2 ≤ ((1 + ‖x‖) * (1 + ‖z‖)) ^ 2 * (1 + ‖y‖) ^ 2 := by
    have : (1 : ℝ) ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ hy
    nlinarith [pow_pos (mul_pos (by linarith : (0 : ℝ) < 1 + ‖x‖) (by linarith : (0 : ℝ) < 1 + ‖z‖)) 2]
  simp only [wA]
  calc |YMFlow.Lib.Misc.kU x y + YMFlow.Lib.Misc.kU y z - YMFlow.Lib.Misc.kU x z| ≤ |YMFlow.Lib.Misc.kU x y| + |YMFlow.Lib.Misc.kU y z| + |YMFlow.Lib.Misc.kU x z| := by
        refine (abs_sub _ _).trans ?_
        linarith [abs_add_le (YMFlow.Lib.Misc.kU x y) (YMFlow.Lib.Misc.kU y z)]
    _ ≤ _ := by linarith

/-- The bound `C_A` of `‖A^k‖`, `k ≤ 2`. -/
def cA (A : LieEnd N) : ℝ := ‖(1 : LieEnd N)‖ + ‖A‖ + ‖A ^ 2‖

theorem norm_pow_le_cA (A : LieEnd N) {k : ℕ} (hk : k ≤ 2) : ‖A ^ k‖ ≤ cA A := by
  have h0 := norm_nonneg (1 : LieEnd N)
  have h1 := norm_nonneg A
  have h2 := norm_nonneg (A ^ 2)
  interval_cases k <;> simp [cA] <;> linarith

theorem cA_nonneg (A : LieEnd N) : 0 ≤ cA A := by
  have h0 := norm_nonneg (1 : LieEnd N)
  have h1 := norm_nonneg A
  have h2 := norm_nonneg (A ^ 2)
  simp only [cA]
  linarith

theorem sum_rev_le (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) {n : ℕ} (hn : n ≤ 2) :
    ∑ k ∈ Finset.range (n + 1), u (n - k) ≤ ∑ k ∈ Finset.range 3, u k := by
  interval_cases n <;> simp [Finset.sum_range_succ] <;> linarith [hu 0, hu 1, hu 2]

/-- Coefficients of `frameK` are bounded by the frame coefficients times a polynomial weight. -/
theorem norm_frameK_le (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (f : ℕ → S → S' → LieEnd N)
    (n : Fin 3) (s : S) (s' : S') :
    ‖frameK X dS dS' f n s s'‖ ≤ cA (adMat X) * ((1 + ‖dS.pos s‖) * (1 + ‖dS'.pos s'‖)) ^ 4 *
      ∑ k ∈ Finset.range 3, ‖f k s s'‖ := by
  set w := (1 + ‖dS.pos s‖) * (1 + ‖dS'.pos s'‖)
  have hw : 1 ≤ w := by
    have := norm_nonneg (dS.pos s)
    have := norm_nonneg (dS'.pos s')
    nlinarith
  rw [frameK_apply]
  refine (norm_sum_le _ _).trans ?_
  have hn : (n : ℕ) ≤ 2 := by omega
  calc ∑ k ∈ Finset.range (n + 1), ‖(YMFlow.Lib.Misc.kU (dS.pos s) (dS'.pos s') ^ k / k.factorial) • adMat X ^ k *
          f (n - k) s s'‖
        ≤ ∑ k ∈ Finset.range (n + 1), cA (adMat X) * w ^ 4 * ‖f (n - k) s s'‖ := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk : k ≤ 2 := by have := Finset.mem_range.mp hk; omega
          refine (frobenius_norm_mul _ _).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [norm_smul, Real.norm_eq_abs]
          have e1 : |YMFlow.Lib.Misc.kU (dS.pos s) (dS'.pos s') ^ k / k.factorial| ≤ w ^ 4 := by
            rw [abs_div, abs_pow, Nat.abs_cast]
            have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
            calc |YMFlow.Lib.Misc.kU (dS.pos s) (dS'.pos s')| ^ k / k.factorial ≤ |YMFlow.Lib.Misc.kU (dS.pos s) (dS'.pos s')| ^ k :=
                  div_le_self (by positivity) hf
              _ ≤ (w ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg _) (abs_kU_le _ _) k
              _ ≤ (w ^ 2) ^ 2 := pow_le_pow_right₀ (one_le_pow₀ hw) hk
              _ = w ^ 4 := by ring
          calc |YMFlow.Lib.Misc.kU (dS.pos s) (dS'.pos s') ^ k / k.factorial| * ‖adMat X ^ k‖ ≤ w ^ 4 * cA (adMat X) :=
                mul_le_mul e1 (norm_pow_le_cA _ hk) (norm_nonneg _) (by positivity)
            _ = cA (adMat X) * w ^ 4 := by ring
    _ = cA (adMat X) * w ^ 4 * ∑ k ∈ Finset.range (n + 1), ‖f (n - k) s s'‖ := by rw [Finset.mul_sum]
    _ ≤ cA (adMat X) * w ^ 4 * ∑ k ∈ Finset.range 3, ‖f k s s'‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (cA_nonneg _) (by positivity))
          exact sum_rev_le (fun k => ‖f k s s'‖) (fun k => norm_nonneg _) hn

/-- The summability hypothesis of the product theorem: weighted moments of the products. -/
def FSum (dS' : SiteData S') (f : ℕ → S → S' → LieEnd N) (g : ℕ → S' → S'' → LieEnd N) : Prop :=
  ∀ a b s s'', a ≤ 2 → b ≤ 2 → Summable (fun s' => ‖f a s s'‖ * ‖g b s' s''‖ * (1 + ‖dS'.pos s'‖) ^ 8)

theorem abs_entry_le (M : LieEnd N) (α β : LieIdx N) : |M α β| ≤ ‖M‖ := by
  rw [frobenius_norm_def]
  have h : ‖M α β‖ ^ (2 : ℝ) ≤ ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ) := by
    calc ‖M α β‖ ^ (2 : ℝ) ≤ ∑ j, ‖M α j‖ ^ (2 : ℝ) :=
          Finset.single_le_sum (f := fun j => ‖M α j‖ ^ (2 : ℝ)) (fun j _ => by positivity)
            (Finset.mem_univ β)
      _ ≤ ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ) :=
          Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖ ^ (2 : ℝ))
            (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ α)
  calc |M α β| = (‖M α β‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (norm_nonneg _)]
        norm_num [Real.norm_eq_abs]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by norm_num)

theorem summable_of_FSum {dS' : SiteData S'} {f : ℕ → S → S' → LieEnd N} {g : ℕ → S' → S'' → LieEnd N}
    (hS : FSum dS' f g) (s : S) (s'' : S'') {F : S' → LieEnd N} (C : ℝ)
    (hF : ∀ s', ‖F s'‖ ≤ C * ((∑ a ∈ Finset.range 3, ‖f a s s'‖) * (∑ b ∈ Finset.range 3, ‖g b s' s''‖) *
      (1 + ‖dS'.pos s'‖) ^ 8)) (α β : LieIdx N) : Summable fun s' => F s' α β := by
  refine Summable.of_norm_bounded (g := fun s' => C * ((∑ a ∈ Finset.range 3, ‖f a s s'‖) *
    (∑ b ∈ Finset.range 3, ‖g b s' s''‖) * (1 + ‖dS'.pos s'‖) ^ 8)) ?_ fun s' => ?_
  · refine Summable.mul_left C ?_
    have e : (fun s' => (∑ a ∈ Finset.range 3, ‖f a s s'‖) * (∑ b ∈ Finset.range 3, ‖g b s' s''‖) *
        (1 + ‖dS'.pos s'‖) ^ 8) = fun s' => ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
          ‖f a s s'‖ * ‖g b s' s''‖ * (1 + ‖dS'.pos s'‖) ^ 8 := by
      funext s'
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
    rw [e]
    refine summable_sum fun a ha => summable_sum fun b hb => ?_
    exact hS a b s s'' (by have := Finset.mem_range.mp ha; omega) (by have := Finset.mem_range.mp hb; omega)
  · rw [Real.norm_eq_abs]
    exact (abs_entry_le _ α β).trans (hF s')

theorem summable_mat {β : Type} {F : β → LieEnd N} (h : ∀ a b, Summable fun x => F x a b) : Summable F :=
  Pi.summable.mpr fun a => Pi.summable.mpr fun b => h a b

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

variable {N : ℕ} {S S' S'' S''' : Type}

theorem mul_addF {F : TKer N S S'} {G G' : TKer N S' S''} (h : F.MulSummable G) (h' : F.MulSummable G') :
    F.mul (G + G') = F.mul G + F.mul G' := by
  funext n s s''
  show _ = F.mul G n s s'' + F.mul G' n s s''
  unfold TKer.mul
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [← Summable.tsum_add (summable_mat (h a b s s'')) (summable_mat (h' a b s s''))]
    exact tsum_congr fun s' => mul_add _ _ _
  · rw [add_zero]

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem sum_tri_le (u : ℕ → ℕ → ℝ) (hu : ∀ a b, 0 ≤ u a b) {c : ℕ} (hc : c ≤ 2) :
    ∑ a ∈ Finset.range (c + 1), u a (c - a) ≤ ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, u a b := by
  have := hu 0 0; have := hu 0 1; have := hu 0 2; have := hu 1 0; have := hu 1 1; have := hu 1 2
  have := hu 2 0; have := hu 2 1; have := hu 2 2
  interval_cases c <;> simp [Finset.sum_range_succ] <;> linarith

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}
variable {S S' S'' : Type}

theorem norm_mul_frameK_le (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (dS'' : SiteData S'')
    (f : ℕ → S → S' → LieEnd N) (g : ℕ → S' → S'' → LieEnd N) (a b : Fin 3) (s : S) (s' : S') (s'' : S'') :
    ‖frameK X dS dS' f a s s' * frameK X dS' dS'' g b s' s''‖ ≤
      cA (adMat X) ^ 2 * ((1 + ‖dS.pos s‖) * (1 + ‖dS''.pos s''‖)) ^ 4 *
        ((∑ a ∈ Finset.range 3, ‖f a s s'‖) * (∑ b ∈ Finset.range 3, ‖g b s' s''‖) *
          (1 + ‖dS'.pos s'‖) ^ 8) := by
  refine (frobenius_norm_mul _ _).trans ?_
  refine (mul_le_mul (norm_frameK_le X dS dS' f a s s') (norm_frameK_le X dS' dS'' g b s' s'')
    (norm_nonneg _) (by have := cA_nonneg (adMat X); positivity)).trans_eq ?_
  generalize (∑ a ∈ Finset.range 3, ‖f a s s'‖) = F
  generalize (∑ b ∈ Finset.range 3, ‖g b s' s''‖) = G
  generalize ‖dS.pos s‖ = u
  generalize ‖dS'.pos s'‖ = v
  generalize ‖dS''.pos s''‖ = w
  ring

theorem norm_convTerm_le (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (dS'' : SiteData S'')
    (f : ℕ → S → S' → LieEnd N) (g : ℕ → S' → S'' → LieEnd N) {m : ℕ} (hm : m ≤ 2) (s : S) (s' : S')
    (s'' : S'') :
    ‖convTerm X dS dS' dS'' f g m s s' s''‖ ≤
      3 * cA (adMat X) * (4 * ((1 + ‖dS.pos s‖) * (1 + ‖dS''.pos s''‖)) ^ 2) ^ 2 *
        ((∑ a ∈ Finset.range 3, ‖f a s s'‖) * (∑ b ∈ Finset.range 3, ‖g b s' s''‖) *
          (1 + ‖dS'.pos s'‖) ^ 8) := by
  set W := (1 + ‖dS.pos s‖) * (1 + ‖dS''.pos s''‖)
  set y := dS'.pos s'
  set T := ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, ‖f a s s'‖ * ‖g b s' s''‖
  have hW : 1 ≤ W := by
    have := norm_nonneg (dS.pos s)
    have := norm_nonneg (dS''.pos s'')
    nlinarith
  have hy : 1 ≤ 1 + ‖y‖ := by have := norm_nonneg y; linarith
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hcA := cA_nonneg (adMat X)
  have hw : ∀ e ≤ 2, |wA (dS.pos s) y (dS''.pos s'') ^ e / e.factorial| ≤ (4 * W ^ 2) ^ 2 * (1 + ‖y‖) ^ 4 := by
    intro e he
    have h1 := abs_wA_le (dS.pos s) y (dS''.pos s'')
    have hf : (1 : ℝ) ≤ e.factorial := by exact_mod_cast e.factorial_pos
    rw [abs_div, abs_pow, Nat.abs_cast]
    have h2 : |wA (dS.pos s) y (dS''.pos s'')| ≤ 4 * W ^ 2 * (1 + ‖y‖) ^ 2 := by
      have : 3 * W ^ 2 * (1 + ‖y‖) ^ 2 ≤ 4 * W ^ 2 * (1 + ‖y‖) ^ 2 := by
        nlinarith [pow_pos (by linarith : (0 : ℝ) < W) 2, pow_pos (by linarith : (0 : ℝ) < 1 + ‖y‖) 2]
      linarith
    have h3 : 1 ≤ 4 * W ^ 2 * (1 + ‖y‖) ^ 2 := by
      have := one_le_pow₀ (n := 2) hW
      have := one_le_pow₀ (n := 2) hy
      nlinarith
    calc |wA (dS.pos s) y (dS''.pos s'')| ^ e / e.factorial ≤ |wA (dS.pos s) y (dS''.pos s'')| ^ e :=
          div_le_self (by positivity) hf
      _ ≤ (4 * W ^ 2 * (1 + ‖y‖) ^ 2) ^ e := pow_le_pow_left₀ (abs_nonneg _) h2 e
      _ ≤ (4 * W ^ 2 * (1 + ‖y‖) ^ 2) ^ 2 := pow_le_pow_right₀ h3 he
      _ = (4 * W ^ 2) ^ 2 * (1 + ‖y‖) ^ 4 := by ring
  have hin : ∀ e ≤ m, ‖∑ a ∈ Finset.range (m - e + 1), f a s s' * g (m - e - a) s' s''‖ ≤ T := by
    intro e he
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => frobenius_norm_mul _ _).trans ?_
    exact sum_tri_le (fun a b => ‖f a s s'‖ * ‖g b s' s''‖) (fun _ _ => by positivity) (by omega)
  have key : ‖convTerm X dS dS' dS'' f g m s s' s''‖ ≤ 3 * cA (adMat X) * ((4 * W ^ 2) ^ 2 * (1 + ‖y‖) ^ 4) * T := by
    simp only [convTerm]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ e ∈ Finset.range (m + 1), ‖(wA (dS.pos s) y (dS''.pos s'') ^ e / e.factorial) • adMat X ^ e *
          ∑ a ∈ Finset.range (m - e + 1), f a s s' * g (m - e - a) s' s''‖
        ≤ ∑ e ∈ Finset.range (m + 1), cA (adMat X) * ((4 * W ^ 2) ^ 2 * (1 + ‖y‖) ^ 4) * T := by
          refine Finset.sum_le_sum fun e he => ?_
          have he' : e ≤ m := by have := Finset.mem_range.mp he; omega
          refine (frobenius_norm_mul _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul ?_ (hin e he') (norm_nonneg _) (by positivity)
          calc |wA (dS.pos s) y (dS''.pos s'') ^ e / e.factorial| * ‖adMat X ^ e‖ ≤
              ((4 * W ^ 2) ^ 2 * (1 + ‖y‖) ^ 4) * cA (adMat X) :=
                mul_le_mul (hw e (he'.trans hm)) (norm_pow_le_cA _ (he'.trans hm)) (norm_nonneg _)
                  (by positivity)
            _ = cA (adMat X) * ((4 * W ^ 2) ^ 2 * (1 + ‖y‖) ^ 4) := by ring
      _ = (m + 1) * (cA (adMat X) * ((4 * W ^ 2) ^ 2 * (1 + ‖y‖) ^ 4) * T) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 3 * (cA (adMat X) * ((4 * W ^ 2) ^ 2 * (1 + ‖y‖) ^ 4) * T) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (m : ℝ) ≤ 2 := by exact_mod_cast hm
          linarith
      _ = _ := by ring
  refine key.trans ?_
  have hT8 : (1 + ‖y‖) ^ 4 * T ≤ (∑ a ∈ Finset.range 3, ‖f a s s'‖) * (∑ b ∈ Finset.range 3, ‖g b s' s''‖) *
      (1 + ‖y‖) ^ 8 := by
    have e : T = (∑ a ∈ Finset.range 3, ‖f a s s'‖) * (∑ b ∈ Finset.range 3, ‖g b s' s''‖) := by
      simp only [T]
      rw [Finset.sum_mul_sum]
    rw [e]
    have h48 : (1 + ‖y‖) ^ 4 ≤ (1 + ‖y‖) ^ 8 := pow_le_pow_right₀ hy (by norm_num)
    have := mul_nonneg (Finset.sum_nonneg fun a (_ : a ∈ Finset.range 3) => norm_nonneg (f a s s'))
      (Finset.sum_nonneg fun b (_ : b ∈ Finset.range 3) => norm_nonneg (g b s' s''))
    nlinarith
  calc 3 * cA (adMat X) * ((4 * W ^ 2) ^ 2 * (1 + ‖y‖) ^ 4) * T =
        3 * cA (adMat X) * (4 * W ^ 2) ^ 2 * ((1 + ‖y‖) ^ 4 * T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hT8 (by positivity)

/-- **Products of kernels given by frame coefficients** (B:111): the product is summable and its frame
coefficients are the magnetic convolution. -/
theorem frameK_mul {X : Lie N} (dS : SiteData S) (dS' : SiteData S') (dS'' : SiteData S'')
    {f : ℕ → S → S' → LieEnd N} {g : ℕ → S' → S'' → LieEnd N} (hf : ∀ k s s', Commute (f k s s') (adMat X))
    (hS : FSum dS' f g) :
    (frameK X dS dS' f).MulSummable (frameK X dS' dS'' g) ∧
      (frameK X dS dS' f).mul (frameK X dS' dS'' g) = frameK X dS dS'' (conv X dS dS' dS'' f g) := by
  have hPe : ∀ (a b : Fin 3) s s'' α β, Summable fun s' =>
      (frameK X dS dS' f a s s' * frameK X dS' dS'' g b s' s'') α β :=
    fun a b s s'' => summable_of_FSum hS s s'' _ (norm_mul_frameK_le X dS dS' dS'' f g a b s · s'')
  have hP : ∀ (a b : Fin 3) s s'', Summable fun s' => frameK X dS dS' f a s s' * frameK X dS' dS'' g b s' s'' :=
    fun a b s s'' => summable_mat (hPe a b s s'')
  have hC : ∀ m ≤ 2, ∀ s s'', Summable fun s' => convTerm X dS dS' dS'' f g m s s' s'' :=
    fun m hm s s'' => summable_mat (summable_of_FSum hS s s'' _ (norm_convTerm_le X dS dS' dS'' f g hm s · s''))
  refine ⟨hPe, ?_⟩
  funext n s s''
  have hn : (n : ℕ) ≤ 2 := by omega
  simp only [TKer.mul]
  set F := frameK X dS dS' f
  set J := frameK X dS' dS'' g
  have e1 : ∀ a b : Fin 3, (if (a : ℕ) + b = n then ∑' s', F a s s' * J b s' s'' else 0) =
      ∑' s', (if (a : ℕ) + b = n then F a s s' * J b s' s'' else 0) := by
    intro a b
    split_ifs <;> simp
  have hP' : ∀ a b : Fin 3, Summable fun s' => if (a : ℕ) + b = n then F a s s' * J b s' s'' else 0 := by
    intro a b
    split_ifs
    · exact hP a b s s''
    · exact summable_zero
  simp only [e1]
  simp only [← Summable.tsum_finsetSum (fun b _ => hP' _ b)]
  rw [← Summable.tsum_finsetSum (fun a _ => summable_sum fun b _ => hP' a b)]
  rw [tsum_congr fun s' => mul_term dS dS' dS'' hf hn s s' s'']
  rw [Summable.tsum_finsetSum (fun k hk => (hC (n - k) (by omega) s s'').mul_left _)]
  rw [frameK_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Summable.tsum_mul_left _ (hC (n - k) (by omega) s s'')]
  rfl

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open Set Complex Filter Topology
open scoped ContDiff
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

lemma sg_ne {f : Link ℤ} {x : Pt ℤ} (h : YMFlow.Lib.Taylor.sg f x ≠ 0) : x = f.1 ∨ x = f.tgt := by
  by_contra hc
  rw [not_or] at hc
  exact h (by simp [YMFlow.Lib.Taylor.sg, hc.1, hc.2])

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ} {S S' S'' : Type}

lemma norm_le_entries (M : LieEnd N) : ‖M‖ ≤ ∑ α, ∑ β, |M α β| := by
  have h : M = ∑ α, ∑ β, M α β • Matrix.single α β (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have h1 : ∀ α β : LieIdx N, ‖Matrix.single α β (1 : ℝ)‖ ≤ 1 := fun α β => by
    rw [Matrix.frobenius_norm_def]
    have : ∑ i, ∑ j, ‖Matrix.single α β (1 : ℝ) i j‖ ^ (2 : ℝ) = 1 := by
      rw [Finset.sum_eq_single α, Finset.sum_eq_single β]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    rw [this, Real.one_rpow]
  conv_lhs => rw [h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_))
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (h1 α β) (abs_nonneg _)).trans (mul_one _).le

end YMFlow.Lib.Resolvent

module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Step
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor18

/-!
# YMFlow.Lib.Taylor.Taylor19

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.JetForm.Coeff`
- `YMFlow.M2.Proofs.CovOps.Grad`
- `YMFlow.M2.Proofs.CriticalField.Wsum`
- `YMFlow.M2.Proofs.LaplaceRadius.QHess`
- `YMFlow.M2.Proofs.Vertices.Torus`
- `YMFlow.M2.Proofs.Contraction.Inv`
- `YMFlow.M2.Proofs.CovOps.Sym`
- `YMFlow.M2.Proofs.CriticalField.Rho`
- `YMFlow.M2.Proofs.FormalTorus.VT.Rho`
- `YMFlow.M2.Proofs.HSForm.Closed`
- `YMFlow.M2.Proofs.Vertices.Rho`
- `YMFlow.M2.Proofs.BypartsP.TermRho`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem evalFin_Bt {l m : ℕ} (F : Form N m) (es : Fin l → Link ℤ) (Xs : Fin l → Lie N)
    (v : Fin m → Fin l → ℝ) :
    F.evalFin (fun k => Bt es Xs (v k)) = MF F es Xs v := by
  classical
  have hsupp : ∀ k, (Bt es Xs (v k)).support ⊆ Finset.univ.image es := by
    intro k e he
    by_contra hn
    apply Finsupp.mem_support_iff.1 he
    rw [Bt_apply]
    refine Finset.sum_eq_zero fun i _ => if_neg fun h => hn ?_
    rw [← h]
    exact Finset.mem_image_of_mem es (Finset.mem_univ i)
  rw [YMFlow.Lib.Gaussian.evalFin_eq_of_subset F _ (fun _ => Finset.univ.image es) hsupp, MF_apply]
  simp only [Bt_apply, ContinuousMultilinearMap.map_sum]
  have hterm : ∀ (fs : Fin m → Link ℤ) (σ : Fin m → Fin l),
      F fs (fun k => if es (σ k) = fs k then v k (σ k) • Xs (σ k) else 0) =
        if fs = es ∘ σ then F (es ∘ σ) (Xs ∘ σ) * ∏ k, v k (σ k) else 0 := by
    intro fs σ
    split_ifs with hfs
    · subst hfs
      simp only [Function.comp_apply, if_true]
      rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
      rfl
    · have : ∃ k, es (σ k) ≠ fs k := by
        by_contra hc
        push Not at hc
        exact hfs (funext fun k => (hc k).symm)
      obtain ⟨k, hk⟩ := this
      exact (F fs).map_coord_zero k (if_neg hk)
  simp only [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_ite_eq']
  rw [if_pos]
  rw [Fintype.mem_piFinset]
  intro k
  exact Finset.mem_image_of_mem es (Finset.mem_univ _)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow
variable {N : ℕ}

theorem decay_of_range {ι ι' : Type} [Fintype ι] [Fintype ι'] (P : Pt ℤ → Fin 3 → Matrix ι ι' ℝ) (R : ℕ)
    (hP : ∀ z n i j, R < pdist z 0 → P z n i j = 0) :
    ∃ c C : ℝ, 0 < c ∧ ∀ z n i j, |P z n i j| ≤ C * Real.exp (-(c * pdist z 0)) := by
  classical
  set box : Finset (Pt ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R
  set B : ℝ := ∑ z ∈ box, ∑ p : Fin 3 × ι × ι', |P z p.1 p.2.1 p.2.2|
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1, B * Real.exp R, one_pos, fun z n i j => ?_⟩
  by_cases hz : R < pdist z 0
  · rw [hP z n i j hz, abs_zero]; positivity
  · push Not at hz
    have hmem : z ∈ box := by
      simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
      intro α
      have h := YMFlow.Lib.LatticeSym.natAbs_le_pdist z 0 α
      simp only [Pi.zero_apply, sub_zero] at h
      have h' : (z α).natAbs ≤ R := h.trans hz
      constructor <;> omega
    have h1 : |P z n i j| ≤ B := by
      have e1 : |P z n i j| ≤ ∑ p : Fin 3 × ι × ι', |P z p.1 p.2.1 p.2.2| :=
        Finset.single_le_sum (f := fun p : Fin 3 × ι × ι' => |P z p.1 p.2.1 p.2.2|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ (n, i, j))
      exact e1.trans (Finset.single_le_sum (f := fun z => ∑ p : Fin 3 × ι × ι', |P z p.1 p.2.1 p.2.2|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hmem)
    have h2 : 1 ≤ Real.exp R * Real.exp (-(1 * pdist z 0)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have : (pdist z 0 : ℝ) ≤ R := by exact_mod_cast hz
      linarith
    calc |P z n i j| ≤ B := h1
      _ ≤ B * (Real.exp R * Real.exp (-(1 * pdist z 0))) := le_mul_of_one_le_right hB0 h2
      _ = _ := by ring

theorem fib_cell (b : ℕ) : Fib (fun a : CellIdx b N => (a.1, a.2.1)) (fun a => a.2.2) := by
  intro i l
  refine ⟨(i.1, i.2.1, l), ⟨rfl, rfl⟩, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hk
  simp only [Prod.mk.injEq] at h1
  exact Prod.ext h1.1 (Prod.ext h1.2 h2)

theorem fib_fun (b : ℕ) : Fib (fun a : FunIdx b N => a.1) (fun a => a.2) := by
  intro i l
  exact ⟨(i.1, l), ⟨rfl, rfl⟩, fun k hk => Prod.ext hk.1 hk.2⟩

/-- A matrix on cell coordinates acting by `E` on the Lie index. -/
def blkC (b : ℕ) (E : LieEnd N) : Matrix (CellIdx b N) (CellIdx b N) ℝ :=
  fun a k => if (a.1, a.2.1) = (k.1, k.2.1) then E a.2.2 k.2.2 else 0

/-- A matrix on function coordinates acting by `E` on the Lie index. -/
def blkF (b : ℕ) (E : LieEnd N) : Matrix (FunIdx b N) (FunIdx b N) ℝ :=
  fun a k => if a.1 = k.1 then E a.2 k.2 else 0

theorem blkC_mul_apply {κ : Type} (b : ℕ) (E : LieEnd N) (M : Matrix (CellIdx b N) κ ℝ)
    (a : CellIdx b N) (j : κ) : (blkC b E * M) a j = ∑ l, E a.2.2 l * M (a.1, a.2.1, l) j := by
  rw [Matrix.mul_apply, ← fib_sum (fib_cell b) a (fun l => E a.2.2 l * M (a.1, a.2.1, l) j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [blkC]
  split_ifs with h
  · simp only [Prod.mk.injEq] at h
    rw [show k = (a.1, a.2.1, k.2.2) from Prod.ext h.1.symm (Prod.ext h.2.symm rfl)]
  · rw [zero_mul]

theorem mul_blkF_apply {κ : Type} (b : ℕ) (E : LieEnd N) (M : Matrix κ (FunIdx b N) ℝ)
    (i : κ) (a : FunIdx b N) : (M * blkF b E) i a = ∑ l, M i (a.1, l) * E l a.2 := by
  rw [Matrix.mul_apply, ← fib_sum (fib_fun b) a (fun l => M i (a.1, l) * E l a.2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [blkF]
  by_cases h : k.1 = a.1
  · rw [if_pos h, if_pos h.symm]
    rw [show k = (a.1, k.2) from Prod.ext h rfl]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

/-- The entries of `∇` at `exp(tθX)` between the cells at `y` and `y'`. -/
def gF (b : ℕ) (θ : Link ℤ → ℝ) (X : Lie N) (t : ℝ) (y y' : Pt ℤ) : Matrix (CellIdx b N) (FunIdx b N) ℝ :=
  fun a a' => (if (a.link y).tgt = a'.pt y' then Ead X (t * θ (a.link y)) a.2.2 a'.2 else 0) -
    (if (a.link y).1 = a'.pt y' then (1 : LieEnd N) a.2.2 a'.2 else 0)

theorem inner_basis (α β : LieIdx N) : inner ℝ (lieBasis N α) (lieBasis N β) = (1 : LieEnd N) α β := by
  rw [orthonormal_iff_ite.mp (lieBasis N).orthonormal α β, Matrix.one_apply]

theorem gradT_eq (b : ℕ) (θ : Link ℤ → ℝ) (X : Lie N) (n : Fin 3) (y y' : Pt ℤ) (a : CellIdx b N)
    (a' : FunIdx b N) : gradT b (YMFlow.Lib.Taylor.linF_CovOps θ X) n y y' a a' = taylorCoeff n (fun t => gF b θ X t y y' a a') := by
  unfold gradT tKernelGen
  congr 1
  funext t
  simp only [covGradZ, Pi.single_apply, gF, YMFlow.Lib.Taylor.linF_CovOps]
  rw [inner_sub_right]
  congr 1
  · split_ifs
    · rfl
    · rw [YMFlow.Lib.SUChart.adSU_zero, inner_zero_right]
  · split_ifs
    · exact inner_basis _ _
    · rw [inner_zero_right]

theorem link_add (b : ℕ) (y : Pt ℤ) (a : CellIdx b N) :
    a.link y = ((a.link 0).1 + coarseZ b y, (a.link 0).2) := by
  refine Prod.ext ?_ rfl
  funext α
  simp only [CellIdx.link, coarseZ, Pi.add_apply, Pi.zero_apply, mul_zero, zero_add]
  ring

theorem pt_add (b : ℕ) (y z : Pt ℤ) (a' : FunIdx b N) : a'.pt (y + z) = a'.pt z + coarseZ b y := by
  funext α
  simp only [FunIdx.pt, coarseZ, Pi.add_apply]
  ring

theorem tgt_iff (b : ℕ) (y z : Pt ℤ) (a : CellIdx b N) (a' : FunIdx b N) :
    (a.link y).tgt = a'.pt (y + z) ↔ (a.link 0).tgt = a'.pt z := by
  rw [link_add b y a, pt_add]
  constructor
  · intro h
    funext α
    have := congrFun h α
    simp only [Link.tgt, Pi.add_apply] at this ⊢
    linarith
  · intro h
    funext α
    have := congrFun h α
    simp only [Link.tgt, Pi.add_apply] at this ⊢
    linarith

theorem src_iff (b : ℕ) (y z : Pt ℤ) (a : CellIdx b N) (a' : FunIdx b N) :
    (a.link y).1 = a'.pt (y + z) ↔ (a.link 0).1 = a'.pt z := by
  rw [link_add b y a, pt_add]
  constructor
  · intro h
    funext α
    have := congrFun h α
    simp only [Pi.add_apply] at this ⊢
    linarith
  · intro h
    funext α
    have := congrFun h α
    simp only [Pi.add_apply] at this ⊢
    linarith

theorem coord_lt (b : ℕ) (r : Fin b) : (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) < b :=
  ⟨Int.natCast_nonneg _, by exact_mod_cast r.2⟩

theorem z_eq_zero_of_src (b : ℕ) (z : Pt ℤ) (a : CellIdx b N) (a' : FunIdx b N)
    (h : (a.link 0).1 = a'.pt z) : z = 0 := by
  funext α
  have e := congrFun h α
  simp only [CellIdx.link, FunIdx.pt, Pi.zero_apply, mul_zero, zero_add] at e ⊢
  obtain ⟨h1, h2⟩ := coord_lt b (a.1 α)
  obtain ⟨h3, h4⟩ := coord_lt b (a'.1 α)
  rcases lt_trichotomy (z α) 0 with hz | hz | hz
  · nlinarith
  · exact hz
  · nlinarith

theorem z_coord_of_tgt (b : ℕ) (z : Pt ℤ) (a : CellIdx b N) (a' : FunIdx b N)
    (h : (a.link 0).tgt = a'.pt z) (α : Dir) : 0 ≤ z α ∧ z α ≤ 1 := by
  have e := congrFun h α
  simp only [Link.tgt, CellIdx.link, FunIdx.pt, Pi.add_apply, Pi.zero_apply, mul_zero, zero_add] at e
  obtain ⟨h1, h2⟩ := coord_lt b (a.1 α)
  obtain ⟨h3, h4⟩ := coord_lt b (a'.1 α)
  have hu : 0 ≤ (unit a.2.1 : Pt ℤ) α ∧ (unit a.2.1 : Pt ℤ) α ≤ 1 := by
    by_cases hα : α = a.2.1
    · subst hα; simp [unit]
    · simp [unit, hα]
  constructor
  · by_contra hz; push Not at hz; nlinarith
  · by_contra hz; push Not at hz; nlinarith

theorem div_of_tgt (b : ℕ) (hb : 0 < b) (z : Pt ℤ) (a : CellIdx b N) (a' : FunIdx b N)
    (h : (a.link 0).tgt = a'.pt z) :
    (a.link 0).tgt 1 / (b : ℤ) = z 1 ∧ (a.link 0).1 1 / (b : ℤ) = 0 := by
  have hbz : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  obtain ⟨h1, h2⟩ := coord_lt b (a.1 1)
  obtain ⟨h3, h4⟩ := coord_lt b (a'.1 1)
  constructor
  · rw [h]
    simp only [FunIdx.pt]
    rw [show (b : ℤ) * z 1 + (a'.1 1 : ℤ) = (a'.1 1 : ℤ) + z 1 * b by ring, Int.add_mul_ediv_right _ _ hbz,
      Int.ediv_eq_zero_of_lt h3 h4, zero_add]
  · simp only [CellIdx.link, Pi.zero_apply, mul_zero, zero_add]
    exact Int.ediv_eq_zero_of_lt h1 h2

theorem thB_link (b : ℕ) (hb : 0 < b) (y z : Pt ℤ) (a : CellIdx b N) (a' : FunIdx b N)
    (h : (a.link 0).tgt = a'.pt z) :
    thB b (a.link y) = thB b (a.link 0) + (y 0 : ℝ) * (z 1 : ℝ) := by
  rw [link_add b y a, thB_shift b hb y (a.link 0)]
  obtain ⟨h1, h2⟩ := div_of_tgt b hb z a a' h
  rw [h1, h2]
  simp

theorem gF_range (b : ℕ) (θ : Link ℤ → ℝ) (X : Lie N) (t : ℝ) (z : Pt ℤ) (hz : 1 < pdist z 0)
    (a : CellIdx b N) (a' : FunIdx b N) : gF b θ X t 0 z a a' = 0 := by
  have h1 : ¬ (a.link 0).tgt = a'.pt z := by
    intro h
    have : pdist z 0 ≤ 1 := by
      rw [YMFlow.Lib.LatticeSym.pdist_le_iff]
      intro α
      have := z_coord_of_tgt b z a a' h α
      simp only [Pi.zero_apply, sub_zero]
      omega
    omega
  have h2 : ¬ (a.link 0).1 = a'.pt z := by
    intro h
    have := z_eq_zero_of_src b z a a' h
    subst this
    rw [YMFlow.Lib.LatticeSym.pdist_self'] at hz
    omega
  simp [gF, h1, h2]

theorem gF_TD (b : ℕ) (θ : Link ℤ → ℝ) (X : Lie N) (y z : Pt ℤ) (a : CellIdx b N) (a' : FunIdx b N) :
    ∃ d, TD (fun t => gF b θ X t y z a a') d := by
  have h0 : TD (fun _ => (0 : ℝ)) ![0, 0, 0] := TD.const 0
  have hE := TD_Ead X (θ (a.link y)) a.2.2 a'.2
  have hc := TD.const ((1 : LieEnd N) a.2.2 a'.2)
  unfold gF
  split_ifs
  · exact ⟨_, hE.sub hc⟩
  · exact ⟨_, hE.sub h0⟩
  · exact ⟨_, h0.sub hc⟩
  · exact ⟨_, h0.sub h0⟩

theorem gF_mag (b : ℕ) (hb : 0 < b) (X : Lie N) (t : ℝ) (y z : Pt ℤ) :
    gF b (thB b) X t y (y + z) = blkC b (Ead X (t * ((y 0 : ℝ) * (z 1 : ℝ)))) * gF b (thB b) X t 0 z := by
  ext a a'
  rw [blkC_mul_apply]
  have hl : ∀ l, CellIdx.link 0 ((a.1, a.2.1, l) : CellIdx b N) = a.link 0 := fun l => rfl
  simp only [gF, hl]
  by_cases h1 : (a.link 0).tgt = a'.pt z
  · have h1' := (tgt_iff b y z a a').2 h1
    rw [thB_link b hb y z a a' h1]
    by_cases h2 : (a.link 0).1 = a'.pt z
    · have h2' := (src_iff b y z a a').2 h2
      simp only [h1, h1', h2, h2', if_true]
      have hz := z_eq_zero_of_src b z a a' h2
      subst hz
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, Ead_zero, mul_sub,
        Finset.sum_sub_distrib]
      rw [← Matrix.mul_apply, ← Matrix.mul_apply, Matrix.one_mul, Matrix.one_mul]
    · have h2' : ¬ (a.link y).1 = a'.pt (y + z) := fun h => h2 ((src_iff b y z a a').1 h)
      simp only [h1, h1', h2, h2', if_true, if_false, sub_zero]
      rw [← Matrix.mul_apply, ← Ead_add]
      congr 2; ring
  · have h1' : ¬ (a.link y).tgt = a'.pt (y + z) := fun h => h1 ((tgt_iff b y z a a').1 h)
    by_cases h2 : (a.link 0).1 = a'.pt z
    · have h2' := (src_iff b y z a a').2 h2
      simp only [h1, h1', h2, h2', if_true, if_false]
      have hz := z_eq_zero_of_src b z a a' h2
      subst hz
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Ead_zero, zero_sub, mul_neg,
        Finset.sum_neg_distrib]
      rw [← Matrix.mul_apply, Matrix.one_mul]
    · have h2' : ¬ (a.link y).1 = a'.pt (y + z) := fun h => h2 ((src_iff b y z a a').1 h)
      simp [h1, h1', h2, h2']

theorem gF_intw (b : ℕ) (X : Lie N) (θ : Link ℤ → ℝ) (t : ℝ) (z : Pt ℤ) :
    blkC b (adMat X) * gF b θ X t 0 z = gF b θ X t 0 z * blkF b (adMat X) := by
  ext a a'
  rw [blkC_mul_apply, mul_blkF_apply]
  have hl : ∀ l, CellIdx.link 0 ((a.1, a.2.1, l) : CellIdx b N) = a.link 0 := fun l => rfl
  have hp : ∀ l, FunIdx.pt z ((a'.1, l) : FunIdx b N) = a'.pt z := fun l => rfl
  simp only [gF, hl, hp]
  by_cases h1 : (a.link 0).tgt = a'.pt z <;> by_cases h2 : (a.link 0).1 = a'.pt z
  · simp only [h1, h2, if_true, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← Matrix.mul_apply, ← Matrix.mul_apply, ← Matrix.mul_apply, ← Matrix.mul_apply, Matrix.mul_one,
      Matrix.one_mul, adMat_mul_Ead]
  · simp only [h1, h2, if_true, if_false, sub_zero]
    rw [← Matrix.mul_apply, ← Matrix.mul_apply, adMat_mul_Ead]
  · simp only [h1, h2, if_true, if_false, zero_sub, mul_neg, neg_mul, Finset.sum_neg_distrib]
    rw [← Matrix.mul_apply, ← Matrix.mul_apply, Matrix.mul_one, Matrix.one_mul]
  · simp [h1, h2]

/-- **`∇` at `exp(t thB_b X)` is covariant.** -/
theorem gradT_cov (b : ℕ) (hb : 0 < b) (X : Lie N) :
    (gradT b (YMFlow.Lib.Taylor.linF_CovOps (thB b) X)).IsCovariantWith (M2.adCell X b) (M2.adFun X b)
      (fun z => rexp (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) (M2.adCell X b)
        (fun n => gradT b (YMFlow.Lib.Taylor.linF_CovOps (thB b) X) n 0 z)) := by
  refine isCovariantWith_mag X (fib_cell b) (gF b (thB b) X) _
    (fun n y y' i j => gradT_eq b _ X n y y' i j)
    (Eventually.of_forall fun t y z => by rw [gF_mag b hb]; rfl)
    (fun z i j => gF_TD b _ X 0 z i j)
    (Eventually.of_forall fun t z => gF_intw b X _ t z)
    (decay_of_range _ 1 fun z n i j hz => ?_)
  rw [gradT_eq]
  have : (fun t => gF b (thB b) X t 0 z i j) = fun _ => 0 := funext fun t => gF_range b _ X t z hz i j
  rw [this, (TD.const (0 : ℝ)).taylor]
  fin_cases n <;> rfl

theorem isCov_gradTilde (b : ℕ) (hb : 0 < b) (X : Lie N) :
    M2.IsCov (M2.adCell X b) (M2.adFun X b) (gradTilde b X) := by
  have : gradTilde b X = gradT b (YMFlow.Lib.Taylor.linF_CovOps (thB b) X) := by
    unfold gradTilde
    congr 1
    funext t
    exact YMFlow.Lib.Taylor.magTilde_eq_CovOps b X t
  rw [this]
  exact ⟨_, gradT_cov b hb X⟩

theorem gradCoarse_eq (X : Lie N) : gradCoarse X = gradT 1 (YMFlow.Lib.Taylor.linF_CovOps (thB 1) X) := by
  unfold gradCoarse
  congr 1
  funext t
  exact YMFlow.Lib.Taylor.magField_eq_CovOps X t

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology ENNReal
open Filter Set
open YMFlow YMFlow.LocalTerms
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The second derivative of `U ↦ f(θ_p U)` at `e, e'` in the directions `Y, Y'` (the term of `actionHess`). -/
def hterm (f : Field ℤ (SU N) → ℝ) (p : Pt ℤ) (U : Field ℤ (SU N)) (e e' : Link ℤ) (Y Y' : Lie N) : ℝ :=
  dirDeriv (fun A => f (translate p (expMul A U))) 0 ![e, e'] ![Y, Y']

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ}
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `D²(u²)(v)[w, w] = 2 (Du(v) w)²` at a zero `v` of `u`. -/
theorem iter_sq_zero {f : W → ℝ} {v : W} (hf : ContDiffAt ℝ 2 f v) (hv : f v = 0) (u : W) :
    iteratedFDeriv ℝ 2 (fun y => f y ^ 2) v ![u, u] = 2 * (fderiv ℝ f v u) ^ 2 := by
  rw [← hess_eq_iter, YMFlow.Lib.Misc.sq_hess hf, hv]; ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε : ℝ}
variable (K : Construction N ε)

/-- The real or imaginary part, as a continuous linear map. -/
def compL (b : Bool) : ℂ →L[ℝ] ℝ := if b then Complex.reCLM else Complex.imCLM

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.M2
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
variable {Lc Lf : ℕ+}
variable {ε : ℝ}

theorem partConv (K : Construction N ε) : M2.Vertices.PartConv K := fun H _ _ hd _ s =>
  ⟨summable_gZ K hd s, summable_lu (logUpsilonNeg H) hd s⟩

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory
open YMFlow YMFlow.M2
variable {N : ℕ} {β : ℝ} (R : WeaklyLocal N β)

theorem dirDeriv_zero' (F : Field ℤ (Lie N) → ℝ) (A : Field ℤ (Lie N)) (es : Fin 0 → Link ℤ)
    (Xs : Fin 0 → Lie N) : dirDeriv F A es Xs = F A := by
  simp [dirDeriv]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow
variable {N : ℕ}

/-- `𝒪_{z,0}` of `∇^{(t)}`. -/
def gC (z : Pt ℤ) : Matrix (CellIdx 1 N) (FunIdx 1 N) ℝ :=
  fun a a' => (if z = unit a.2.1 then (1 : LieEnd N) a.2.2 a'.2 else 0) -
    (if z = 0 then (1 : LieEnd N) a.2.2 a'.2 else 0)

theorem link_one_CovOps (a : CellIdx 1 N) : a.link 0 = (0, a.2.1) := by
  refine Prod.ext ?_ rfl
  funext α
  simp [CellIdx.link, Fin.val_eq_zero]

theorem pt_one (z : Pt ℤ) (a' : FunIdx 1 N) : a'.pt z = z := by
  funext α
  simp [FunIdx.pt, Fin.val_eq_zero]

theorem gF_one (X : Lie N) (t : ℝ) (z : Pt ℤ) : gF 1 (thB 1) X t 0 z = gC z := by
  ext a a'
  have hθ : thB 1 ((0 : Pt ℤ), a.2.1) = 0 := by
    rw [thB_one]; simp [YMFlow.Lib.Laplace.th1]
  simp only [gF, gC, pt_one, YMFlow.Lib.Taylor.link_one_CovOps, hθ, mul_zero, Ead_zero, Link.tgt, zero_add]
  congr 1
  · by_cases h : unit a.2.1 = z
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  · by_cases h : (0 : Pt ℤ) = z
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

theorem gradCoarse_row (X : Lie N) (n : Fin 3) (z : Pt ℤ) :
    gradCoarse X n 0 z = ![gC z, 0, 0] n := by
  ext a a'
  rw [gradCoarse_eq, gradT_eq]
  simp only [gF_one]
  rw [(TD.const (gC z a a')).taylor]
  fin_cases n <;> rfl

theorem gC_eq_zero (z : Pt ℤ) (hz : (z 0 : ℝ) * (z 1 : ℝ) ≠ 0) : (gC z : Matrix (CellIdx 1 N) (FunIdx 1 N) ℝ) = 0 := by
  have h0 : z ≠ 0 := by rintro rfl; simp at hz
  have hu : ∀ i : Dir, z ≠ unit i := by
    rintro i rfl
    apply hz
    by_cases h : i = 0
    · subst h; simp [unit]
    · simp [unit, Ne.symm h]
  ext a a'
  simp [gC, h0, hu]

/-- The coefficients of `∇^{(t)}`. -/
theorem gradCoarse_coeff (X : Lie N) {Pz : Pt ℤ → Fin 3 → Matrix (CellIdx 1 N) (FunIdx 1 N) ℝ}
    (h : (gradCoarse X).IsCovariantWith (M2.adCell X 1) (M2.adFun X 1) Pz) (z : Pt ℤ) :
    Pz z 0 = gC z ∧ Pz z 1 = 0 ∧ Pz z 2 = 0 := by
  rw [coeff_eq h z]
  have hrow : (fun n => gradCoarse X n 0 z) = ![gC z, 0, 0] := by
    funext n; exact gradCoarse_row X n z
  rw [hrow]
  refine ⟨rfl, ?_, ?_⟩
  · rw [rexp_1]
    by_cases hz : (z 0 : ℝ) * (z 1 : ℝ) = 0
    · simp [hz]
    · simp [gC_eq_zero z hz]
  · rw [rexp_2]
    by_cases hz : (z 0 : ℝ) * (z 1 : ℝ) = 0
    · simp [hz]
    · simp [gC_eq_zero z hz]

/-- The column `h(k)` with the entries `e^{ik_i} - 1`. -/
def hcol (k : Dir → ℝ) : Matrix (CellIdx 1 N) (FunIdx 1 N) ℂ :=
  Matrix.of fun a a' => if a.2.2 = a'.2 then Complex.exp ((k a.2.1 : ℂ) * Complex.I) - 1 else 0

theorem tsum_two (u : Pt ℤ) (c : ℂ) (f : Pt ℤ → ℂ) :
    ∑' z, ((if z = u then c else 0) - (if z = 0 then c else 0)) * f z = c * f u - c * f 0 := by
  have e : (fun z => ((if z = u then c else 0) - (if z = 0 then c else 0)) * f z) =
      fun z => (if z = u then c * f u else 0) - (if z = 0 then c * f 0 else 0) := by
    funext z
    split_ifs with h1 h2 <;> subst_vars <;> ring
  rw [e, Summable.tsum_sub (hasSum_ite_eq u _).summable (hasSum_ite_eq 0 _).summable, tsum_ite_eq,
    tsum_ite_eq]

theorem tSymbol_gradCoarse (X : Lie N) {Pz : Pt ℤ → Fin 3 → Matrix (CellIdx 1 N) (FunIdx 1 N) ℝ}
    (h : (gradCoarse X).IsCovariantWith (M2.adCell X 1) (M2.adFun X 1) Pz) (k : Dir → ℝ) :
    tSymbol Pz 0 k = hcol k ∧ tSymbol Pz 1 k = 0 ∧ tSymbol Pz 2 k = 0 := by
  have hc := gradCoarse_coeff X h
  refine ⟨?_, ?_, ?_⟩
  · ext a a'
    simp only [tSymbol, (hc _).1, gC, hcol, Matrix.of_apply]
    have e : ∀ z : Pt ℤ, ((((if z = unit a.2.1 then (1 : LieEnd N) a.2.2 a'.2 else 0) -
        (if z = 0 then (1 : LieEnd N) a.2.2 a'.2 else 0) : ℝ)) : ℂ) =
        (if z = unit a.2.1 then (((1 : LieEnd N) a.2.2 a'.2 : ℝ) : ℂ) else 0) -
          (if z = 0 then (((1 : LieEnd N) a.2.2 a'.2 : ℝ) : ℂ) else 0) := by
      intro z; split_ifs <;> simp
    simp only [e]
    rw [tsum_two, YMFlow.Lib.Resolvent.ewave_unit, YMFlow.Lib.OneStep.ewave_zero, Matrix.one_apply]
    split_ifs <;> simp
  · ext a a'
    simp [tSymbol, (hc _).2.1]
  · ext a a'
    simp [tSymbol, (hc _).2.2]

/-- The entry `(i, j)` of `f k` depends only on `k (d i j)`. -/
def DepOn {ι ι' : Type} (f : (Dir → ℝ) → Matrix ι ι' ℂ) (d : ι → ι' → Dir) : Prop :=
  ∀ k k' i j, k (d i j) = k' (d i j) → f k i j = f k' i j

theorem shift_apply (k : Dir → ℝ) (s : ℝ) (j l : Dir) (h : j ≠ l) :
    (k + s • (Pi.single j 1 : Dir → ℝ)) l = k l := by
  simp [Ne.symm h]

theorem momDeriv_eq_zero {ι ι' : Type} {f : (Dir → ℝ) → Matrix ι ι' ℂ} {d : ι → ι' → Dir}
    (hf : DepOn f d) {j : Dir} (k : Dir → ℝ) (i : ι) (i' : ι') (h : j ≠ d i i') :
    momDeriv f j k i i' = 0 := by
  have e : (fun s : ℝ => f (k + s • Pi.single j 1) i i') = fun _ => f k i i' :=
    funext fun s => hf _ _ i i' (shift_apply k s j _ h)
  simp only [momDeriv, e, deriv_const]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.DepOn

open Filter Topology
open YMFlow
variable {N : ℕ}

theorem momDeriv {ι ι' : Type} {f : (Dir → ℝ) → Matrix ι ι' ℂ} {d : ι → ι' → Dir}
    (hf : DepOn f d) (j : Dir) : DepOn (YMFlow.momDeriv f j) d := by
  intro k k' i i' h
  have e : (fun s : ℝ => f (k + s • Pi.single j 1) i i') = fun s => f (k' + s • Pi.single j 1) i i' := by
    funext s
    apply hf
    simp only [Pi.add_apply, Pi.smul_apply, h]
  simp only [YMFlow.momDeriv, e]

end YMFlow.Lib.Taylor.DepOn

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow
variable {N : ℕ}

theorem momDeriv_ne {ι ι' : Type} {f : (Dir → ℝ) → Matrix ι ι' ℂ} {d : ι → ι' → Dir}
    (hf : DepOn f d) {j : Dir} {k : Dir → ℝ} {i : ι} {i' : ι'} (h : momDeriv f j k i i' ≠ 0) :
    d i i' = j := by
  by_contra h'
  exact h (momDeriv_eq_zero hf k i i' (Ne.symm h'))

theorem momDeriv2_ne {ι ι' : Type} {f : (Dir → ℝ) → Matrix ι ι' ℂ} {d : ι → ι' → Dir}
    (hf : DepOn f d) {j j' : Dir} {k : Dir → ℝ} {i : ι} {i' : ι'}
    (h : momDeriv (momDeriv f j) j' k i i' ≠ 0) : d i i' = j ∧ d i i' = j' := by
  refine ⟨?_, momDeriv_ne (hf.momDeriv j) h⟩
  by_contra h'
  apply h
  have e : (fun s : ℝ => momDeriv f j (k + s • Pi.single j' 1) i i') = fun _ => 0 :=
    funext fun s => momDeriv_eq_zero hf _ i i' (Ne.symm h')
  simp only [YMFlow.momDeriv] at e ⊢
  simp only [e, deriv_const]

theorem mul_eq_zero_of_supp {ι κ ι' : Type} [Fintype κ] (F : Matrix ι κ ℂ) (G : Matrix κ ι' ℂ)
    (δ : κ → Dir) {j j' : Dir} (hF : ∀ i l, F i l ≠ 0 → δ l = j) (hG : ∀ l i', G l i' ≠ 0 → δ l = j')
    (h : j ≠ j') : F * G = 0 := by
  ext i i'
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h1 : F i l = 0
  · rw [h1, zero_mul]
  · by_cases h2 : G l i' = 0
    · rw [h2, mul_zero]
    · exact absurd ((hF i l h1).symm.trans (hG l i' h2)) h

theorem moyal1_dep {ι κ ι' : Type} [Fintype ι] [Fintype κ] (adE : Matrix ι ι ℝ)
    {f : (Dir → ℝ) → Matrix ι κ ℂ} {g : (Dir → ℝ) → Matrix κ ι' ℂ} (δ : κ → Dir)
    (hf : DepOn f (fun _ l => δ l)) (hg : DepOn g (fun l _ => δ l)) (k : Dir → ℝ) :
    moyal1 adE f g k = 0 := by
  have h1 : momDeriv f 0 k * momDeriv g 1 k = 0 :=
    mul_eq_zero_of_supp _ _ δ (fun i l h => momDeriv_ne hf h) (fun l i h => momDeriv_ne hg h) (by decide)
  have h2 : momDeriv f 1 k * momDeriv g 0 k = 0 :=
    mul_eq_zero_of_supp _ _ δ (fun i l h => momDeriv_ne hf h) (fun l i h => momDeriv_ne hg h) (by decide)
  simp [moyal1, h1, h2, adLeftC]

theorem moyal2_dep {ι κ ι' : Type} [Fintype ι] [Fintype κ] (adE : Matrix ι ι ℝ)
    {f : (Dir → ℝ) → Matrix ι κ ℂ} {g : (Dir → ℝ) → Matrix κ ι' ℂ} (δ : κ → Dir)
    (hf : DepOn f (fun _ l => δ l)) (hg : DepOn g (fun l _ => δ l)) (k : Dir → ℝ) :
    moyal2 adE f g k = 0 := by
  have h1 : momDeriv (momDeriv f 0) 0 k * momDeriv (momDeriv g 1) 1 k = 0 :=
    mul_eq_zero_of_supp _ _ δ (fun i l h => (momDeriv2_ne hf h).1) (fun l i h => (momDeriv2_ne hg h).1)
      (by decide)
  have h2 : momDeriv (momDeriv f 1) 1 k * momDeriv (momDeriv g 0) 0 k = 0 :=
    mul_eq_zero_of_supp _ _ δ (fun i l h => (momDeriv2_ne hf h).1) (fun l i h => (momDeriv2_ne hg h).1)
      (by decide)
  have h3 : momDeriv (momDeriv f 0) 1 k = 0 := by
    ext i l
    by_contra h
    have := momDeriv2_ne hf h
    exact absurd (this.1.symm.trans this.2) (by decide)
  simp [moyal2, h1, h2, h3, adLeftC]

theorem momDeriv_zero_fun {ι ι' : Type} (j : Dir) :
    momDeriv (fun _ : Dir → ℝ => (0 : Matrix ι ι' ℂ)) j = fun _ => 0 := by
  funext k
  ext i i'
  simp [momDeriv]

theorem moyal1_zero_right {ι κ ι' : Type} [Fintype ι] [Fintype κ] (adE : Matrix ι ι ℝ)
    (f : (Dir → ℝ) → Matrix ι κ ℂ) (k : Dir → ℝ) :
    moyal1 adE f (fun _ => (0 : Matrix κ ι' ℂ)) k = 0 := by
  simp [moyal1, momDeriv_zero_fun, adLeftC]

theorem moyal1_zero_left {ι κ ι' : Type} [Fintype ι] [Fintype κ] (adE : Matrix ι ι ℝ)
    (g : (Dir → ℝ) → Matrix κ ι' ℂ) (k : Dir → ℝ) :
    moyal1 adE (fun _ => (0 : Matrix ι κ ℂ)) g k = 0 := by
  simp [moyal1, momDeriv_zero_fun, adLeftC]

theorem hcol_dep : DepOn (fun k => (hcol k : Matrix (CellIdx 1 N) (FunIdx 1 N) ℂ)) (fun l _ => l.2.1) := by
  intro k k' i j h
  simp only [hcol, Matrix.of_apply] at h ⊢
  rw [h]

theorem hcolH_dep : DepOn (fun k => (hcol k : Matrix (CellIdx 1 N) (FunIdx 1 N) ℂ).conjTranspose)
    (fun _ l => l.2.1) := by
  intro k k' i j h
  simp only [Matrix.conjTranspose_apply, hcol, Matrix.of_apply] at h ⊢
  rw [h]

theorem hcolH_mul_hcol (k : Dir → ℝ) :
    (hcol k : Matrix (CellIdx 1 N) (FunIdx 1 N) ℂ).conjTranspose * hcol k =
      ((M2.hSq k : ℝ) : ℂ) • (1 : Matrix (FunIdx 1 N) (FunIdx 1 N) ℂ) := by
  ext a a''
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, hcol, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, M2.hSq]
  have hfin : ∀ x y : Dir → Fin 1, x = y := fun x y => Subsingleton.elim x y
  by_cases h : a.2 = a''.2
  · have ha : a = a'' := Prod.ext (hfin _ _) h
    rw [if_pos ha, mul_one, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single a.2]
    · rw [if_pos rfl, if_pos h, Complex.normSq_eq_conj_mul_self]
      rfl
    · intro β _ hβ
      rw [if_neg hβ, star_zero, zero_mul]
    · simp
  · have ha : a ≠ a'' := fun e => h (congrArg Prod.snd e)
    rw [if_neg ha, mul_zero]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun β _ => ?_
    by_cases h1 : β = a.2
    · subst h1
      rw [if_neg h, mul_zero]
    · rw [if_neg h1, star_zero, zero_mul]

theorem gradCoarse_cov (X : Lie N) : ∃ Oz, (gradCoarse X).IsCovariantWith (M2.adCell X 1) (M2.adFun X 1) Oz := by
  rw [gradCoarse_eq]
  exact ⟨_, gradT_cov 1 one_pos X⟩

theorem gradSq (hC : M2.Covariant.Stmt) (X : Lie N) :
    M2.IsCov (M2.adFun X 1) (M2.adFun X 1) ((gradCoarse X).adj.mul (gradCoarse X)) ∧
    ∀ Pz, ((gradCoarse X).adj.mul (gradCoarse X)).IsCovariantWith (M2.adFun X 1) (M2.adFun X 1) Pz →
      ∀ k, tSymbol Pz 0 k = ((M2.hSq k : ℝ) : ℂ) • (1 : Matrix (FunIdx 1 N) (FunIdx 1 N) ℂ) ∧
        tSymbol Pz 1 k = 0 ∧ tSymbol Pz 2 k = 0 := by
  obtain ⟨Oz, hO⟩ := gradCoarse_cov X
  have P1 := hC.2.1
  have hZ : (0 : TKernel (FunIdx 1 N) (FunIdx 1 N)).IsCovariantWith (M2.adFun X 1) (M2.adFun X 1)
      (fun z n => if z = 0 ∧ n = 0 then 0 else 0) :=
    isCovariantWith_const 0 (by simp) (fun n y y' => by simp)
  have hA := P1 (CellIdx 1 N) (FunIdx 1 N) (FunIdx 1 N) (M2.adCell X 1) (M2.adFun X 1) (M2.adFun X 1)
    (adCell_transpose X 1) (adFun_transpose X 1) (adFun_transpose X 1) _ _ Oz _ hO hZ
  obtain ⟨Pz', hP'⟩ := hA.2.1
  have hB := P1 (FunIdx 1 N) (CellIdx 1 N) (FunIdx 1 N) (M2.adFun X 1) (M2.adCell X 1) (M2.adFun X 1)
    (adFun_transpose X 1) (adCell_transpose X 1) (adFun_transpose X 1) _ _ Pz' Oz hP' hO
  refine ⟨hB.1, fun Pz hPz k => ?_⟩
  have hS := tSymbol_gradCoarse X hO
  have hadj : ∀ n k, tSymbol Pz' n k = (tSymbol Oz n k).conjTranspose := fun n k => hA.2.2.1 Pz' hP' n k
  have f0 : tSymbol Pz' 0 = fun k => (hcol k).conjTranspose := by
    funext k; rw [hadj, (hS k).1]
  have f1 : tSymbol Pz' 1 = fun _ => 0 := by
    funext k; rw [hadj, (hS k).2.1, Matrix.conjTranspose_zero]
  have f2 : tSymbol Pz' 2 = fun _ => 0 := by
    funext k; rw [hadj, (hS k).2.2, Matrix.conjTranspose_zero]
  have g0 : tSymbol Oz 0 = fun k => hcol k := funext fun k => (hS k).1
  have g1 : tSymbol Oz 1 = fun _ => 0 := funext fun k => (hS k).2.1
  obtain ⟨e0, e1, e2⟩ := hB.2.2.2 Pz hPz k
  refine ⟨?_, ?_, ?_⟩
  · rw [e0, f0, g0]; exact hcolH_mul_hcol k
  · rw [e1, f0, f1, g0, g1, moyal1_dep _ (fun l : CellIdx 1 N => l.2.1) hcolH_dep hcol_dep]
    simp
  · rw [e2, f0, f1, f2, g0, g1, (hS k).2.2, moyal1_zero_right, moyal1_zero_left,
      moyal2_dep _ (fun l : CellIdx 1 N => l.2.1) hcolH_dep hcol_dep]
    simp

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Topology Matrix.Norms.Frobenius
open Filter Set
open YMFlow
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `ρ(V Q_i(U)⁻¹)`. -/
def gρ (K : Construction N ε) (V : SU N) (i : Dir) (U : Field ℤ (SU N)) : ℝ := YMFlow.rho (V * (K.q i U)⁻¹)

theorem dep_q (K : Construction N ε) (i : Dir) : DependsOn (K.q i) ((YMFlow.Lib.Taylor.XB K : Finset (Link ℤ)) : Set (Link ℤ)) :=
  fun U V h => K.q_local i U V fun l hl => h l ((YMFlow.Lib.Misc.mem_ball_iff l i _).1 hl)

theorem dep_gρ (K : Construction N ε) (V : SU N) (i : Dir) :
    DependsOn (gρ K V i) ((YMFlow.Lib.Taylor.XB K : Finset (Link ℤ)) : Set (Link ℤ)) := fun U U' h => by
  unfold gρ; rw [dep_q K i U U' h]

/-- `ρ(V W⁻¹)` in the matrix entries of `V` and `W`. -/
def rhoM (M : YMFlow.Lib.SUChart.Mat N) (w : Fin N → Fin N → ℂ) : ℝ :=
  1 - (∑ a, ∑ k, M a k * starRingEnd ℂ (w a k)).re / N

theorem contDiff_rhoM {k : WithTop ℕ∞} : ContDiff ℝ k (fun x : YMFlow.Lib.SUChart.Mat N × (Fin N → Fin N → ℂ) => rhoM x.1 x.2) := by
  unfold rhoM
  have h1 : ∀ a k' : Fin N, ContDiff ℝ k (fun x : YMFlow.Lib.SUChart.Mat N × (Fin N → Fin N → ℂ) => x.1 a k') := fun a k' =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) k').comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Fin N → ℂ) a).comp
        (ContinuousLinearMap.fst ℝ (YMFlow.Lib.SUChart.Mat N) (Fin N → Fin N → ℂ)))).contDiff
  have h2 : ∀ a k' : Fin N, ContDiff ℝ k (fun x : YMFlow.Lib.SUChart.Mat N × (Fin N → Fin N → ℂ) => starRingEnd ℂ (x.2 a k')) :=
    fun a k' => (Complex.conjCLE.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) k').comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Fin N → ℂ) a).comp
          (ContinuousLinearMap.snd ℝ (YMFlow.Lib.SUChart.Mat N) (Fin N → Fin N → ℂ))))).contDiff
  have h3 : ContDiff ℝ k (fun x : YMFlow.Lib.SUChart.Mat N × (Fin N → Fin N → ℂ) =>
      ∑ a, ∑ k', x.1 a k' * starRingEnd ℂ (x.2 a k')) :=
    ContDiff.sum fun a _ => ContDiff.sum fun k' _ => (h1 a k').mul (h2 a k')
  exact contDiff_const.sub ((Complex.reCLM.contDiff.comp h3).div_const _)

theorem gρ_eq (K : Construction N ε) (V : SU N) (i : Dir) (U : Field ℤ (SU N)) :
    gρ K V i U = rhoM (V : YMFlow.Lib.SUChart.Mat N) fun a k => ((K.q i U : SU N) : YMFlow.Lib.SUChart.Mat N) a k := by
  unfold gρ rhoM
  rw [rho_eq_rhoF]
  rfl

/-- `ρ(exp(tA) Q_i(exp(b) exp(v))⁻¹)` for `x = (t, b, v)`. -/
def Rρ (K : Construction N ε) (i : Dir) (A : Lie N) (x : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) : ℝ :=
  Gc (gρ K (expSU (x.1 • A)) i) (YMFlow.Lib.Taylor.XB K) 1 x.2

/-- **The coarse terms are smooth near `0`.** -/
theorem contDiffAt_Rρ (K : Construction N ε) (i : Dir) (A : Lie N) (k : ℕ) :
    ContDiffAt ℝ k (Rρ K i A) 0 := by
  obtain ⟨L, hLc, hL⟩ := exists_lgk (N := N) k
  obtain ⟨δ, hδ, hnear⟩ := gc_eq_near hL
  set F : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) → ℝ := fun x =>
    rhoM (NormedSpace.exp (x.1 • A.mat)) (chartSU (K.q i) (YMFlow.Lib.Taylor.XB K) 1 (muL L (YMFlow.Lib.Taylor.XB K) x.2)) with hF
  have heq : Rρ K i A =ᶠ[𝓝 0] F := by
    have hm : ∀ᶠ x in 𝓝 (0 : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))), ‖x.2‖ < δ := by
      have : Tendsto (fun x : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) => ‖x.2‖) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_snd.norm.tendsto (0 : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))))
      exact this.eventually (gt_mem_nhds hδ)
    filter_upwards [hm] with x hx
    unfold Rρ Gc
    have h1 := hnear (YMFlow.Lib.Taylor.XB K) (fun U => (K.q i U : YMFlow.Lib.SUChart.Mat N)) (fun U U' h => by show (K.q i U : YMFlow.Lib.SUChart.Mat N) = K.q i U'; rw [dep_q K i U U' h]) 1 x.2 hx
    rw [gρ_eq, h1]
    rfl
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hq : ContDiffAt ℝ k (chartSU (K.q i) (YMFlow.Lib.Taylor.XB K) 1) (muL L (YMFlow.Lib.Taylor.XB K) (0 : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))).2) := by
    rw [show (0 : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))).2 = 0 from rfl, muL_zero hL]
    exact (YMFlow.Lib.Taylor.contDiffAt_qchart K i).of_le (by exact_mod_cast le_top)
  have h2 : ContDiffAt ℝ k (fun x : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) =>
      chartSU (K.q i) (YMFlow.Lib.Taylor.XB K) 1 (muL L (YMFlow.Lib.Taylor.XB K) x.2)) 0 :=
    ContDiffAt.comp (f := fun x : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) => muL L (YMFlow.Lib.Taylor.XB K) x.2) 0 hq
      ((contDiff_muL hLc (YMFlow.Lib.Taylor.XB K)).comp contDiff_snd).contDiffAt
  have h3 : ContDiffAt ℝ k (fun x : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) =>
      NormedSpace.exp (x.1 • A.mat)) 0 :=
    (YMFlow.Lib.SUChart.contDiff_exp_mat.comp (contDiff_fst.smul contDiff_const)).contDiffAt
  have h4 : ContDiffAt ℝ k (fun x : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) =>
      (NormedSpace.exp (x.1 • A.mat), chartSU (K.q i) (YMFlow.Lib.Taylor.XB K) 1 (muL L (YMFlow.Lib.Taylor.XB K) x.2))) 0 := h3.prodMk h2
  have h5 := ContDiffAt.comp (g := fun y : YMFlow.Lib.SUChart.Mat N × (Fin N → Fin N → ℂ) => rhoM y.1 y.2)
    (0 : ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N))) (contDiff_rhoM.contDiffAt) h4
  exact h5

/-- The derivative of a coarse term along `β`, as a function of `(t, v)`. -/
def Ψρ (K : Construction N ε) (i : Dir) (A : Lie N) (β : YMFlow.Lib.Taylor.XB K → Lie N) (x : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N)) : ℝ :=
  fderiv ℝ (Rρ K i A) (x.1, (0, x.2)) (0, (β, 0))

theorem contDiffAt_Ψρ (K : Construction N ε) (i : Dir) (A : Lie N) (β : YMFlow.Lib.Taylor.XB K → Lie N) (k : ℕ) :
    ContDiffAt ℝ k (Ψρ K i A β) 0 := by
  have h1 : ContDiffAt ℝ k (fderiv ℝ (Rρ K i A)) 0 :=
    (contDiffAt_Rρ K i A (k + 1)).fderiv_right (by push_cast; exact le_rfl)
  set j : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N) →L[ℝ] ℝ × ((YMFlow.Lib.Taylor.XB K → Lie N) × (YMFlow.Lib.Taylor.XB K → Lie N)) :=
    (ContinuousLinearMap.fst ℝ ℝ (YMFlow.Lib.Taylor.XB K → Lie N)).prod
      ((ContinuousLinearMap.inr ℝ (YMFlow.Lib.Taylor.XB K → Lie N) (YMFlow.Lib.Taylor.XB K → Lie N)).comp
        (ContinuousLinearMap.snd ℝ ℝ (YMFlow.Lib.Taylor.XB K → Lie N))) with hj
  have h2 : ContDiffAt ℝ k (fun x : ℝ × (YMFlow.Lib.Taylor.XB K → Lie N) => fderiv ℝ (Rρ K i A) (j x)) 0 := by
    have : j 0 = 0 := map_zero j
    exact (by rw [this]; exact h1 : ContDiffAt ℝ k (fderiv ℝ (Rρ K i A)) (j 0)).comp 0 j.contDiff.contDiffAt
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (β, (0 : YMFlow.Lib.Taylor.XB K → Lie N)))).contDiff.contDiffAt).comp 0 h2

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.VT

open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}
variable {Lc Lf : ℕ+}

end YMFlow.Lib.Taylor.VT

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem exists_norm_bound {E : Type*} [NormedAddCommGroup E] {f : (ι → SU N) → E}
    (hf : Continuous f) : ∃ C, 0 ≤ C ∧ ∀ U, ‖f U‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  exact ⟨max C 0, le_max_right _ _, fun U => (hC (f U) ⟨U, trivial, rfl⟩).trans (le_max_left _ _)⟩

/-- The integrand of the identity of `IsExtDeriv`, as a function of the vector. -/
def extT (φ : (ι → SU N) → ℝ) (a b : HS.VecIdx ι N) (U : ι → SU N) (x : ι → Lie N) : ℝ :=
  -(inner ℝ (x b.1) (lieBasis N b.2)) * HS.vDeriv φ U (HS.basisAt a)
    + inner ℝ (x a.1) (lieBasis N a.2) * HS.vDeriv φ U (HS.basisAt b)
    + (if a.1 = b.1 then lieBracketPair (x a.1) (lieBasis N a.2) (lieBasis N b.2) else 0) * φ U

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}
variable {Lc Lf : ℕ+}

theorem taylorCoeff_const_mul (c : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    taylorCoeff n (fun s => c * g s) = c * taylorCoeff n g := by
  unfold taylorCoeff
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]

theorem taylorCoeff_two_sq (g : ℝ → ℝ) (hg : ContDiffAt ℝ 2 g 0) (h0 : g 0 = 0) :
    taylorCoeff 2 (fun s => g s * g s) = deriv g 0 ^ 2 := by
  unfold taylorCoeff
  rw [iteratedDeriv_fun_mul hg hg]
  simp [Finset.sum_range_succ, h0, iteratedDeriv_one, Nat.factorial]
  ring

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Nat
open Set Metric
variable {N : ℕ} {ε : ℝ}

/-- The fine link of the block of `f` at the position `e` of the ball read by `q`. -/
def blockLink (K : Construction N ε) {Lf Lc : ℕ+} (f : Link (Torus Lc)) (e : Link ℤ) : Link (Torus Lf) :=
  projLink Lf (e.1 + coarseZ K.b (liftPt f.1), e.2)

/-- The coordinates read by the `ρ`-term of `f`. -/
def ellR (K : Construction N ε) {Lf Lc : ℕ+} (f : Link (Torus Lc)) :
    EF N Lf Lc →L[ℝ] (YMFlow.Lib.Taylor.Cc K × Lie N) :=
  (ContinuousLinearMap.pi fun e : YMFlow.Lib.Taylor.XB K =>
    ((ContinuousLinearMap.proj (blockLink K f e.1) : Field (Torus Lf) (Lie N) →L[ℝ] Lie N)).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod
    (((ContinuousLinearMap.proj f : Field (Torus Lc) (Lie N) →L[ℝ] Lie N)).comp
      (ContinuousLinearMap.snd ℝ _ _))

end YMFlow.Lib.Taylor

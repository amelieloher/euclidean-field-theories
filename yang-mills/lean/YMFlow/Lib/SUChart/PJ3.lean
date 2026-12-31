module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import YMFlow.Lib.Graphs.Graphs04
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.SUChart.PJ1
public import YMFlow.Lib.SUChart.PJ2
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor18
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor24
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Defs.Lattice
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Paper.Defs.AppB

/-!
# YMFlow.Lib.SUChart.PJ3

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.CovOps.Ids`: `linkE`, `linkE_apply`, `covGrad_zero`, `sC`, `sF`, `covGrad_zero_sF`, `covGrad_zero_sC`, `sum_cells`, `gF_inner`, `tdMul_eq`, `mul_taylor`, `unique`, …
- `YMFlow.M2.Proofs.CovOps.Sym`: 
- `YMFlow.M2.Proofs.CovOps.Taylor`: 
- `YMFlow.M2.Proofs.CovOps.Zero`: `tsum_mat`, `comp_apply`
- `YMFlow.M2.Proofs.CovOps.Cop`: `summable_prodfin`, `summable_link`, `tsum_link`, `sum_free`, `sum_cell_one`, `comp_free`
-/

@[expose] public section

section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.Lib.SUChart

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Links and cells -/

/-- The fine links as pairs of a cell and a link of the cell. -/
def linkE (b : ℕ) (hb : 0 < b) : (Pt ℤ × (Dir → Fin b) × Dir) ≃ Link ℤ where
  toFun p := (fun α => (b : ℤ) * p.1 α + (p.2.1 α : ℤ), p.2.2)
  invFun l := (fun α => l.1 α / (b : ℤ),
    fun α => ⟨(l.1 α % (b : ℤ)).toNat, by
      have h1 := Int.emod_nonneg (l.1 α) (show (b : ℤ) ≠ 0 by exact_mod_cast hb.ne')
      have h2 := Int.emod_lt_of_pos (l.1 α) (show (0 : ℤ) < b by exact_mod_cast hb)
      omega⟩, l.2)
  left_inv := by
    rintro ⟨y, r, i⟩
    have hbz : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext α
      obtain ⟨h1, h2⟩ := YMFlow.Lib.Taylor.coord_lt b (r α)
      show ((b : ℤ) * y α + (r α : ℤ)) / (b : ℤ) = y α
      rw [add_comm, Int.add_mul_ediv_left _ _ hbz, Int.ediv_eq_zero_of_lt h1 h2, zero_add]
    · funext α
      obtain ⟨h1, h2⟩ := YMFlow.Lib.Taylor.coord_lt b (r α)
      apply Fin.ext
      show (((b : ℤ) * y α + (r α : ℤ)) % (b : ℤ)).toNat = r α
      rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h1 h2, Int.toNat_natCast]
  right_inv := by
    rintro ⟨x, i⟩
    refine Prod.ext ?_ rfl
    funext α
    have h1 := Int.emod_nonneg (x α) (show (b : ℤ) ≠ 0 by exact_mod_cast hb.ne')
    show (b : ℤ) * (x α / (b : ℤ)) + ((x α % (b : ℤ)).toNat : ℤ) = x α
    rw [Int.toNat_of_nonneg h1, Int.mul_ediv_add_emod]

theorem linkE_apply (b : ℕ) (hb : 0 < b) (y : Pt ℤ) (a : CellIdx b N) :
    linkE b hb (y, a.1, a.2.1) = a.link y := rfl

theorem covGrad_zero (U : Field ℤ (SU N)) (p : Pt ℤ) (Y : Lie N) (f : Link ℤ) (hf : f ∉ YMFlow.Lib.Misc.sL p) :
    covGradZ U (Pi.single p Y) f = 0 := by
  simp only [YMFlow.Lib.Misc.sL, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at hf
  have h1 : f.1 ≠ p := fun h => hf.1 f.2 (Prod.ext h.symm rfl)
  have h2 : f.tgt ≠ p := fun h => hf.2 f.2 (Prod.ext (by
    show p - unit f.2 = f.1
    rw [← h]; simp [Link.tgt]) rfl)
  rw [covGradZ, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, adSU_zero, sub_zero]

/-- The cells of the links at the points of the cell `y''`. -/
def sC (b N : ℕ) (hb : 0 < b) (y'' : Pt ℤ) : Finset (Pt ℤ) :=
  Finset.univ.biUnion fun k : FunIdx b N => (YMFlow.Lib.Misc.sL (k.pt y'')).image fun f => ((linkE b hb).symm f).1

/-- The links of these cells. -/
def sF (b N : ℕ) (hb : 0 < b) (y'' : Pt ℤ) : Finset (Link ℤ) :=
  (sC b N hb y'' ×ˢ (Finset.univ : Finset ((Dir → Fin b) × Dir))).map (linkE b hb).toEmbedding

theorem covGrad_zero_sF (b : ℕ) (hb : 0 < b) (U : Field ℤ (SU N)) (y'' : Pt ℤ) (k : FunIdx b N) (Y : Lie N)
    (f : Link ℤ) (hf : f ∉ sF b N hb y'') : covGradZ U (Pi.single (k.pt y'') Y) f = 0 := by
  refine covGrad_zero U _ Y f fun h => hf ?_
  refine Finset.mem_map.2 ⟨(linkE b hb).symm f, Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩, by simp⟩
  exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_image.2 ⟨f, h, rfl⟩⟩

theorem covGrad_zero_sC (b : ℕ) (hb : 0 < b) (U : Field ℤ (SU N)) (y'' : Pt ℤ) (k : FunIdx b N) (Y : Lie N)
    (y' : Pt ℤ) (hy : y' ∉ sC b N hb y'') (a : CellIdx b N) :
    covGradZ U (Pi.single (k.pt y'') Y) (a.link y') = 0 := by
  refine covGrad_zero U _ Y _ fun h => hy (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _,
    Finset.mem_image.2 ⟨_, h, ?_⟩⟩)
  rw [← linkE_apply b hb, Equiv.symm_apply_apply]

/-- A sum over cells and cell coordinates is a sum over links and Lie indices. -/
theorem sum_cells (b : ℕ) (hb : 0 < b) (S : Finset (Pt ℤ)) (g : Link ℤ → LieIdx N → ℝ) :
    ∑ y' ∈ S, ∑ j : CellIdx b N, g (j.link y') j.2.2 =
      ∑ f ∈ (S ×ˢ (Finset.univ : Finset ((Dir → Fin b) × Dir))).map (linkE b hb).toEmbedding, ∑ l, g f l := by
  rw [Finset.sum_map, Finset.sum_product]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem gF_inner (b : ℕ) (θ : Link ℤ → ℝ) (X : Lie N) (t : ℝ) (y y' : Pt ℤ) (a : CellIdx b N)
    (a' : FunIdx b N) : YMFlow.Lib.Taylor.gF b θ X t y y' a a' = inner ℝ (lieBasis N a.2.2)
      (covGradZ (YMFlow.Lib.Taylor.linF_CovOps θ X t) (Pi.single (a'.pt y') (lieBasis N a'.2)) (a.link y)) := by
  simp only [covGradZ, Pi.single_apply, YMFlow.Lib.Taylor.gF, YMFlow.Lib.Taylor.linF_CovOps]
  rw [inner_sub_right]
  congr 1
  · split_ifs
    · rfl
    · rw [adSU_zero, inner_zero_right]
  · split_ifs
    · exact (YMFlow.Lib.Taylor.inner_basis _ _).symm
    · rw [inner_zero_right]

/-! ## Products of Taylor coefficients -/

theorem tdMul_eq (d e : Fin 3 → ℝ) (n : Fin 3) :
    YMFlow.Lib.Taylor.tdMul d e n = ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = n then d a * e b else 0 := by
  fin_cases n <;> simp [YMFlow.Lib.Taylor.tdMul, Fin.sum_univ_three]

theorem mul_taylor {ι κ μ : Type} [Fintype κ] (O : TKernel ι κ) (O' : TKernel κ μ)
    (F : ℝ → Pt ℤ → Pt ℤ → Matrix ι κ ℝ) (G : ℝ → Pt ℤ → Pt ℤ → Matrix κ μ ℝ)
    (hF : ∀ y y' i j, YMFlow.Lib.Taylor.TD (fun t => F t y y' i j) (fun n => O n y y' i j))
    (hG : ∀ y y' i j, YMFlow.Lib.Taylor.TD (fun t => G t y y' i j) (fun n => O' n y y' i j)) (y y'' : Pt ℤ) (S : Finset (Pt ℤ))
    (hS : ∀ t, ∀ y' ∉ S, ∀ j k, G t y' y'' j k = 0) (i : ι) (k : μ) :
    YMFlow.Lib.Taylor.TD (fun t => ∑ y' ∈ S, ∑ j, F t y y' i j * G t y' y'' j k) (fun n => (O.mul O') n y y'' i k) := by
  have h := YMFlow.Lib.Taylor.TD.sum S fun y' _ => YMFlow.Lib.Taylor.TD.sum Finset.univ fun j _ => (hF y y' i j).mul (hG y' y'' j k)
  have hz : ∀ b, ∀ y' ∉ S, O' b y' y'' = 0 := by
    intro b y' hy'
    ext j k
    have h1 := (hG y' y'' j k).taylor b
    have h2 : (fun t => G t y' y'' j k) = fun _ => 0 := funext fun t => hS t y' hy' j k
    rw [h2, (YMFlow.Lib.Taylor.TD.const (0 : ℝ)).taylor] at h1
    rw [← h1]
    fin_cases b <;> rfl
  have e : (fun n => (O.mul O') n y y'' i k) = ∑ y' ∈ S, ∑ j, YMFlow.Lib.Taylor.tdMul (fun n => O n y y' i j)
      (fun n => O' n y' y'' j k) := by
    funext n
    have hc : ∀ a b : Fin 3, (O a).comp (O' b) y y'' = ∑ y' ∈ S, O a y y' * O' b y' y'' := fun a b =>
      tsum_eq_sum fun y' hy' => by rw [hz b y' hy', Matrix.mul_zero]
    simp only [TKernel.mul, hc, Finset.sum_apply, tdMul_eq, Matrix.sum_apply]
    have h1 : ∀ a b : Fin 3, (if (a : ℕ) + b = n then ∑ y' ∈ S, O a y y' * O' b y' y'' else 0) i k =
        ∑ y' ∈ S, ∑ j, if (a : ℕ) + b = n then O a y y' i j * O' b y' y'' j k else 0 := by
      intro a b
      split_ifs
      · simp only [Matrix.sum_apply, Matrix.mul_apply]
      · simp
    simp only [h1]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [e]
  exact h

theorem _root_.YMFlow.Lib.Taylor.TD.unique {f g : ℝ → ℝ} {d e : Fin 3 → ℝ} (hf : YMFlow.Lib.Taylor.TD f d) (hg : YMFlow.Lib.Taylor.TD g e) (h : f =ᶠ[𝓝 0] g) : d = e := by
  funext n
  rw [← (hf.congr h).taylor n, hg.taylor n]

theorem _root_.YMFlow.Lib.Taylor.TD.of_exists {f : ℝ → ℝ} (h : ∃ d, YMFlow.Lib.Taylor.TD f d) : YMFlow.Lib.Taylor.TD f (fun n : Fin 3 => taylorCoeff n f) := by
  obtain ⟨d, hd⟩ := h
  have : (fun n : Fin 3 => taylorCoeff n f) = d := funext fun n => hd.taylor n
  rw [this]; exact hd

/-! ## `𝒦̃∇̃ = 0` and `𝒦∇^{(t)} = 0` -/

theorem hess_mul_grad (W : LocalTerms N c Cj) (b : ℕ) (hb : 0 < b) (X : Lie N)
    (hst : ∀ᶠ t in 𝓝 (0 : ℝ), Stat W (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X t)) :
    (tKernelOf b fun t => actionHess W (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X t)).mul (gradT b (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X)) = 0 := by
  funext n y y''
  ext i k
  have hF : ∀ y y' i j, YMFlow.Lib.Taylor.TD (fun t => HF W b (YMFlow.Lib.Taylor.thB b) X t y y' i j)
      (fun n => (tKernelOf b fun t => actionHess W (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X t)) n y y' i j) := fun y y' i j =>
    YMFlow.Lib.Taylor.TD.of_exists ⟨_, YMFlow.Lib.Taylor.hess_TD W (YMFlow.Lib.Taylor.thB b) (by norm_num) zero_le_one (YMFlow.Lib.Taylor.abs_thB_le b hb) X _ _ _ _⟩
  have hG : ∀ y y' i j, YMFlow.Lib.Taylor.TD (fun t => YMFlow.Lib.Taylor.gF b (YMFlow.Lib.Taylor.thB b) X t y y' i j)
      (fun n => gradT b (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X) n y y' i j) := fun y y' i j => by
    simp only [YMFlow.Lib.Taylor.gradT_eq]
    exact YMFlow.Lib.Taylor.TD.of_exists (YMFlow.Lib.Taylor.gF_TD b _ X y y' i j)
  have h := mul_taylor _ _ _ _ hF hG y y'' (sC b N hb y'') (fun t y' hy' j k' => ?_) i k
  · have h0 : (fun t => ∑ y' ∈ sC b N hb y'', ∑ j, HF W b (YMFlow.Lib.Taylor.thB b) X t y y' i j *
        YMFlow.Lib.Taylor.gF b (YMFlow.Lib.Taylor.thB b) X t y' y'' j k) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hst] with t ht
      simp only [HF, gF_inner]
      rw [sum_cells b hb _ fun f l => actionHess W (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X t) (i.link y) f (lieBasis N i.2.2) (lieBasis N l) *
        inner ℝ (lieBasis N l) (covGradZ (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X t) (Pi.single (k.pt y'') (lieBasis N k.2)) f)]
      rw [← hess_grad W _ ht (i.link y) (lieBasis N i.2.2) (k.pt y'') (lieBasis N k.2) (sF b N hb y'')
        fun f hf => covGrad_zero_sF b hb _ _ k _ f hf]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [actionHess_basis_right]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have := congrFun (h.unique (YMFlow.Lib.Taylor.TD.const 0) h0) n
    rw [this]
    fin_cases n <;> rfl
  · rw [gF_inner, covGrad_zero_sC b hb _ y'' k' _ y' hy' j, inner_zero_right]

theorem eventually_abs_le {t₀ : ℝ} (ht₀ : 0 < t₀) : ∀ᶠ t in 𝓝 (0 : ℝ), |t| ≤ t₀ := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ht₀] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  exact ht.le

theorem gradTilde_eq (b : ℕ) (X : Lie N) : gradTilde b X = gradT b (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X) := by
  unfold gradTilde
  congr 1
  funext t
  exact YMFlow.Lib.Taylor.magTilde_eq_CovOps b X t

theorem Ktilde_mul_grad (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) : (Ktilde K.b W0 X).mul (gradTilde K.b X) = 0 := by
  obtain ⟨t₀, ht₀, h⟩ := stat_magField K hI
  rw [Ktilde_eq, gradTilde_eq]
  exact hess_mul_grad _ K.b (YMFlow.Lib.Misc.K_b_pos K) X ((eventually_abs_le ht₀).mono fun t ht => (h X hX c Cj W0 t ht).2)

/-! ## `Q'∇̃ψ = ∇^{(t)}(ψ(b·))` -/

theorem qF_TD (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1) (y y' : Pt ℤ)
    (a : CellIdx 1 N) (a' : CellIdx K.b N) : ∃ d, YMFlow.Lib.Taylor.TD (fun t => qF K X t y y' a a') d := by
  have hg := eventually_good K hI X hX
  obtain ⟨z, rfl⟩ : ∃ z, y' = y + z := ⟨y' - y, by abel⟩
  have h0 : ∀ l, ∃ d, YMFlow.Lib.Taylor.TD (fun t => qF K X t 0 z (a.1, a.2.1, l) a') d := fun l => by
    obtain ⟨d, hd⟩ := qD_TD K hI X hX a.2.1 (atLink (a'.link z) (lieBasis N a'.2.2)) (lieBasis N l)
    exact ⟨d, hd.congr (hg.mono fun t ht => (qF_zero K X t ht z (a.1, a.2.1, l) a').symm)⟩
  choose d hd using h0
  have h1 := YMFlow.Lib.Taylor.TD.sum Finset.univ fun l _ => (YMFlow.Lib.Taylor.TD_Ead X ((y 0 : ℝ) * (z 1 : ℝ)) a.2.2 l).mul (hd l)
  refine ⟨_, h1.congr (hg.mono fun t ht => ?_)⟩
  simp only
  rw [qF_mag K X t ht, YMFlow.Lib.Taylor.blkC_mul_apply]

theorem atLink_sum {κ : Type} (s : Finset κ) (e : Link ℤ) (a : κ → ℝ) (Y : κ → Lie N) :
    atLink e (∑ k ∈ s, a k • Y k) = ∑ k ∈ s, a k • atLink e (Y k) := by
  funext l
  rw [Finset.sum_apply]
  simp only [atLink, Pi.smul_apply, Pi.single_apply]
  split_ifs <;> simp

theorem dq_basis (K : Construction N ε) (U : Field ℤ (SU N)) (i : Dir) (e : Link ℤ) (V u : Lie N) :
    ∑ l, inner ℝ u (dq K U i (atLink e (lieBasis N l))) * inner ℝ (lieBasis N l) V =
      inner ℝ u (dq K U i (atLink e V)) := by
  conv_rhs => rw [← (lieBasis N).sum_repr' V, atLink_sum, dq_sum, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dq_smul, inner_smul_right, mul_comm]

theorem translate_covGrad (U : Field ℤ (SU N)) (v p : Pt ℤ) (Y : Lie N) :
    translate v (covGradZ U (Pi.single p Y)) = covGradZ (translate v U) (Pi.single (p - v) Y) := by
  funext e
  simp only [translate, covGradZ, Pi.single_apply, Link.tgt]
  have h1 : e.1 + v + unit e.2 = p ↔ e.1 + unit e.2 = p - v := by
    rw [eq_sub_iff_add_eq, add_right_comm]
  have h2 : e.1 + v = p ↔ e.1 = p - v := eq_sub_iff_add_eq.symm
  simp only [h1, h2]

/-- The row of `Q'∇̃` for a fixed small `t`. -/
theorem q_row (K : Construction N ε) (X : Lie N) (t : ℝ) (ht : Good K X t) (y y'' : Pt ℤ) (a : CellIdx 1 N)
    (k : FunIdx K.b N) :
    ∑ y' ∈ sC K.b N (YMFlow.Lib.Misc.K_b_pos K) y'', ∑ j, qF K X t y y' a j * YMFlow.Lib.Taylor.gF K.b (YMFlow.Lib.Taylor.thB K.b) X t y' y'' j k =
      inner ℝ (lieBasis N a.2.2) (dq K (translate (coarseZ K.b y) (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t)) a.2.1
        (covGradZ (translate (coarseZ K.b y) (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t))
          (Pi.single (k.pt y'' - coarseZ K.b y) (lieBasis N k.2)))) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  set U := YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t
  set v := coarseZ K.b y
  have hq : ∀ y' (j : CellIdx K.b N), qF K X t y y' a j = inner ℝ (lieBasis N a.2.2)
      (dq K (translate v U) a.2.1 (atLink ((j.link y').1 - v, (j.link y').2) (lieBasis N j.2.2))) := by
    intro y' j
    obtain ⟨z, rfl⟩ : ∃ z, y' = y + z := ⟨y' - y, by abel⟩
    rw [qF_dq K X t ht, link_add' K.b y z j]
    simp only [v, add_sub_cancel_right]
    rfl
  simp only [hq, gF_inner]
  rw [sum_cells K.b hb _ fun f l => inner ℝ (lieBasis N a.2.2)
    (dq K (translate v U) a.2.1 (atLink (f.1 - v, f.2) (lieBasis N l))) *
      inner ℝ (lieBasis N l) (covGradZ U (Pi.single (k.pt y'') (lieBasis N k.2)) f)]
  simp only [dq_basis]
  rw [← inner_sum, ← dq_sum, ← translate_covGrad]
  congr 2
  funext l
  rw [Finset.sum_apply]
  simp only [atLink, Pi.single_apply, translate]
  have hiff : ∀ f : Link ℤ, (l = (f.1 - v, f.2)) ↔ ((l.1 + v, l.2) : Link ℤ) = f := by
    intro f
    constructor
    · intro h; subst h; simp
    · intro h; subst h; simp
  simp only [hiff]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (covGrad_zero_sF K.b hb U y'' k _ _ h).symm

/-- The constant entries of the restriction `ψ ↦ ψ(b·)`. -/
def rsM (b N : ℕ) (y y' : Pt ℤ) (a : FunIdx 1 N) (a' : FunIdx b N) : ℝ :=
  if y = y' ∧ (∀ i, (a'.1 i : ℕ) = 0) ∧ a.2 = a'.2 then 1 else 0

theorem restr_TD (b : ℕ) (y y' : Pt ℤ) (a : FunIdx 1 N) (a' : FunIdx b N) :
    YMFlow.Lib.Taylor.TD (fun _ => rsM b N y y' a a') (fun n => restrB b N n y y' a a') := by
  have : (fun n : Fin 3 => restrB b N n y y' a a') = ![rsM b N y y' a a', 0, 0] := by
    funext n
    fin_cases n <;> simp [restrB, rsM]
  rw [this]; exact YMFlow.Lib.Taylor.TD.const _

theorem single_coarse (b : ℕ) (hb : 0 < b) (k : FunIdx b N) (y'' w : Pt ℤ) (Y : Lie N) :
    (Pi.single (k.pt y'') Y : Pt ℤ → Lie N) (coarseZ b w) =
      if ∀ i, (k.1 i : ℕ) = 0 then (Pi.single y'' Y : Pt ℤ → Lie N) w else 0 := by
  have hbz : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  have key : coarseZ b w = k.pt y'' ↔ (∀ i, (k.1 i : ℕ) = 0) ∧ w = y'' := by
    constructor
    · intro h
      have h1 : ∀ i, (k.1 i : ℕ) = 0 ∧ w i = y'' i := by
        intro i
        have e := congrFun h i
        simp only [coarseZ, FunIdx.pt] at e
        obtain ⟨h1, h2⟩ := YMFlow.Lib.Taylor.coord_lt b (k.1 i)
        have e1 : (k.1 i : ℤ) = b * (w i - y'' i) := by linarith
        have e2 : w i - y'' i = 0 := by
          rcases lt_trichotomy (w i - y'' i) 0 with hz | hz | hz
          · nlinarith
          · exact hz
          · nlinarith
        rw [e2, mul_zero] at e1
        exact ⟨by exact_mod_cast e1, by linarith⟩
      exact ⟨fun i => (h1 i).1, funext fun i => (h1 i).2⟩
    · rintro ⟨h, rfl⟩
      funext i
      simp [coarseZ, FunIdx.pt, h i]
  simp only [Pi.single_apply, key]
  by_cases h1 : ∀ i, (k.1 i : ℕ) = 0
  · simp [h1]
  · rw [if_neg (fun h => h1 h.1), if_neg h1]

theorem qPrime_mul_grad (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1) :
    (qPrime K X).mul (gradTilde K.b X) = (gradCoarse X).mul (restrB K.b N) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  rw [gradTilde_eq, YMFlow.Lib.Taylor.gradCoarse_eq]
  funext n y y''
  ext a k
  have hQ : ∀ y y' i j, YMFlow.Lib.Taylor.TD (fun t => qF K X t y y' i j) (fun n => qPrime K X n y y' i j) := fun y y' i j =>
    YMFlow.Lib.Taylor.TD.of_exists (qF_TD K hI X hX y y' i j)
  have hG : ∀ (b : ℕ) y y' i j, YMFlow.Lib.Taylor.TD (fun t => YMFlow.Lib.Taylor.gF b (YMFlow.Lib.Taylor.thB b) X t y y' i j)
      (fun n => gradT b (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X) n y y' i j) := fun b y y' i j => by
    simp only [YMFlow.Lib.Taylor.gradT_eq]
    exact YMFlow.Lib.Taylor.TD.of_exists (YMFlow.Lib.Taylor.gF_TD b _ X y y' i j)
  have h1 := mul_taylor _ _ _ _ hQ (hG K.b) y y'' (sC K.b N hb y'') (fun t y' hy' j k' => by
    rw [gF_inner, covGrad_zero_sC K.b hb _ y'' k' _ y' hy' j, inner_zero_right]) a k
  have h2 := mul_taylor _ _ _ (fun _ => rsM K.b N) (hG 1) (restr_TD K.b) y y'' {y''} (fun t y' hy' j k' => by
    rw [Finset.mem_singleton] at hy'
    exact if_neg fun h => hy' h.1) a k
  refine congrFun (h1.unique h2 ?_) n
  filter_upwards [eventually_good K hI X hX] with t ht
  rw [q_row K X t ht]
  have hsm : ∀ p, absSU (hol (translate (coarseZ K.b y) (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t)) p) ≤ K.δ₀ := fun p => by
    rw [YMFlow.Lib.Taylor.translate_linF K.b hb, YMFlow.Lib.Haar.absSU_hol_gauge]; exact (ht.1 p).le
  rw [dq_grad K _ hsm, ht.2 y a.2.1]
  have hsh : ∀ w, (Pi.single (k.pt y'' - coarseZ K.b y) (lieBasis N k.2) : Pt ℤ → Lie N) (coarseZ K.b w) =
      if ∀ i, (k.1 i : ℕ) = 0 then (Pi.single y'' (lieBasis N k.2) : Pt ℤ → Lie N) (w + y) else 0 := by
    intro w
    rw [← single_coarse K.b hb k y'' (w + y)]
    have : coarseZ K.b w = k.pt y'' - coarseZ K.b y ↔ coarseZ K.b (w + y) = k.pt y'' := by
      rw [eq_sub_iff_add_eq]
      have : coarseZ K.b w + coarseZ K.b y = coarseZ K.b (w + y) := by
        funext k; simp only [coarseZ, Pi.add_apply]; ring
      rw [this]
    simp only [Pi.single_apply, this]
  have h0 : (0 : Pt ℤ) = coarseZ K.b 0 := by funext k; simp [coarseZ]
  rw [hsh, h0, hsh, Finset.sum_singleton]
  have hf1 : a.link y = (y, a.2.1) := by
    refine Prod.ext ?_ rfl
    funext k
    have : ((a.1 k : ℕ) : ℤ) = 0 := by have := (a.1 k).2; omega
    simp only [CellIdx.link, this]; simp
  have hpt : ∀ j : FunIdx 1 N, j.pt y'' = y'' := by
    intro j
    funext k
    have : ((j.1 k : ℕ) : ℤ) = 0 := by have := (j.1 k).2; omega
    simp only [FunIdx.pt, this]; simp
  simp only [gF_inner, hpt, hf1, rsM, true_and, ← YMFlow.Lib.Taylor.magField_eq_CovOps]
  by_cases h : ∀ i, (k.1 i : ℕ) = 0
  · simp only [h, implies_true, if_true, true_and]
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    simp only [covGradZ, Link.tgt, zero_add, add_comm (unit a.2.1) y]
  · simp [h, adSU_zero]

end YMFlow.Lib.SUChart
end
end

section

noncomputable section

open Filter Topology

namespace YMFlow.Lib.SUChart

open YMFlow

variable {N : ℕ}

/-! ## The coefficients of `∇^{(t)}` -/

/-! ## Functions of the momentum depending on one coordinate -/

/-! ## `∇^{(t)*}∇^{(t)}` -/

end YMFlow.Lib.SUChart
end
end

section

noncomputable section

open Filter Topology

namespace YMFlow.Lib.SUChart

open YMFlow

variable {N : ℕ}

/-! ## `E` on a coordinate space -/

end YMFlow.Lib.SUChart
end
end

section

noncomputable section

open scoped Topology Matrix.Norms.Frobenius
open Filter

namespace YMFlow.Lib.SUChart

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Products of `t`-kernels -/

theorem tsum_mat {ι κ : Type} {f : Pt ℤ → Matrix ι κ ℝ} (h : ∀ i j, Summable fun z => f z i j) (i : ι) (j : κ) :
    (∑' z, f z) i j = ∑' z, f z i j := by
  have hs : Summable f := Pi.summable.2 fun i => Pi.summable.2 fun j => h i j
  exact (congrFun (tsum_apply hs) j).trans (tsum_apply (Pi.summable.1 hs i))

theorem comp_apply {ι κ μ : Type} [Fintype κ] (O : KernelM ι κ) (O' : KernelM κ μ) (y y' : Pt ℤ)
    (h : ∀ i j k, Summable fun z => O y z i j * O' z y' j k) (i : ι) (k : μ) :
    O.comp O' y y' i k = ∑' z, ∑ j, O y z i j * O' z y' j k := by
  unfold KernelM.comp
  rw [tsum_mat fun i k => ?_]
  · rfl
  · simp only [Matrix.mul_apply]
    exact summable_sum fun j _ => h i j k

/-! ## `Q'` at `t = 0` -/

/-! ## `𝒞⁻¹` at `t = 0` -/

end YMFlow.Lib.SUChart
end
end

section

noncomputable section

open scoped Topology

namespace YMFlow.Lib.SUChart

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## Sums over cells and free links -/

theorem summable_prodfin {β : Type} [Finite β] (F : Pt ℤ × β → ℝ) (h : ∀ p, Summable fun z => F (z, p)) :
    Summable F := by
  cases nonempty_fintype β
  rw [← summable_abs_iff, summable_prod_of_nonneg fun _ => abs_nonneg _]
  refine ⟨fun z => Summable.of_finite, ?_⟩
  simp only [tsum_fintype]
  exact summable_sum fun p _ => (h p).abs

theorem summable_link (b : ℕ) (hb : 0 < b) (h : Link ℤ → ℝ) (hs : ∀ p, Summable fun z => h (linkE b hb (z, p))) :
    Summable h :=
  (linkE b hb).summable_iff.1 (summable_prodfin (fun q => h (linkE b hb q)) hs)

theorem tsum_link (b : ℕ) (hb : 0 < b) (h : Link ℤ → ℝ) (hs : ∀ p, Summable fun z => h (linkE b hb (z, p))) :
    ∑' z, ∑ p, h (linkE b hb (z, p)) = ∑' f, h f := by
  have h1 : Summable fun q => h (linkE b hb q) := summable_prodfin _ hs
  rw [← (linkE b hb).tsum_eq h, h1.tsum_prod]
  exact tsum_congr fun z => (tsum_fintype _).symm

theorem sum_free (b : ℕ) (G : CellIdx b N → ℝ) (h : ∀ j, inTree b (j.link 0) → G j = 0) :
    ∑ j : FreeIdx b N, G j.1 = ∑ j, G j := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun j : CellIdx b N => ¬ inTree b (j.link 0)) (by simp) G]
  refine Finset.sum_filter_of_ne fun j _ hj ht => hj (h j ht)

theorem sum_cell_one (b : ℕ) (hb : 0 < b) (z : Pt ℤ) (g : Link ℤ → LieIdx N → ℝ) :
    ∑ j : CellIdx b N, g (j.link z) j.2.2 = ∑ p, ∑ l, g (linkE b hb (z, p)) l := by
  have h := sum_cells b hb {z} g
  rw [Finset.sum_singleton, Finset.sum_map, Finset.sum_product, Finset.sum_singleton] at h
  exact h

/-- The composition of a kernel on the free links with a kernel from the free links, both diagonal in the Lie
index. -/
theorem comp_free (b : ℕ) (hb : 0 < b) {κ : Type} (G B : Kern) (O : KernelM (FreeIdx b N) (FreeIdx b N))
    (O' : KernelM (FreeIdx b N) κ) (li : κ → LieIdx N) (e₂ : κ → Link ℤ) (y y₂ : Pt ℤ)
    (hG : ∀ e f, inTree b f → G e f = 0)
    (hO : ∀ z a j, O y z a j = if a.1.2.2 = j.1.2.2 then G (a.1.link y) (j.1.link z) else 0)
    (hO' : ∀ z j k, O' z y₂ j k = if j.1.2.2 = li k then B (j.1.link z) (e₂ k) else 0)
    (hs : ∀ a j k, Summable fun z => O y z a j * O' z y₂ j k) (a : FreeIdx b N) (k : κ) :
    O.comp O' y y₂ a k = if a.1.2.2 = li k then ∑' f, G (a.1.link y) f * B f (e₂ k) else 0 := by
  rw [comp_apply O O' y y₂ hs]
  have h1 : ∀ z, ∑ j, O y z a j * O' z y₂ j k =
      if a.1.2.2 = li k then ∑ p, G (a.1.link y) (linkE b hb (z, p)) * B (linkE b hb (z, p)) (e₂ k) else 0 := by
    intro z
    simp only [hO, hO']
    rw [sum_free b (fun j => (if a.1.2.2 = j.2.2 then G (a.1.link y) (j.link z) else 0) *
      if j.2.2 = li k then B (j.link z) (e₂ k) else 0) fun j hj => by
        rw [hG _ _ ((YMFlow.Lib.Graphs.inTree_link b z j).2 hj), ite_self, zero_mul]]
    rw [sum_cell_one b hb z fun f l => (if a.1.2.2 = l then G (a.1.link y) f else 0) *
      if l = li k then B f (e₂ k) else 0]
    have h2 : ∀ f : Link ℤ, ∑ l, (if a.1.2.2 = l then G (a.1.link y) f else 0) *
        (if l = li k then B f (e₂ k) else 0) = if a.1.2.2 = li k then G (a.1.link y) f * B f (e₂ k) else 0 := by
      intro f
      rw [Fintype.sum_eq_single a.1.2.2 fun l hl => by rw [if_neg hl.symm, zero_mul], if_pos rfl]
      split_ifs <;> simp
    simp only [h2]
    split_ifs <;> simp
  simp only [h1]
  by_cases hk : a.1.2.2 = li k
  · simp only [if_pos hk]
    refine tsum_link b hb (fun f => G (a.1.link y) f * B f (e₂ k)) fun p => ?_
    by_cases ht : inTree b (CellIdx.link 0 ((p.1, p.2, a.1.2.2) : CellIdx b N))
    · refine summable_zero.congr fun z => ?_
      rw [show linkE b hb (z, p) = CellIdx.link z ((p.1, p.2, a.1.2.2) : CellIdx b N) from rfl,
        hG _ _ ((YMFlow.Lib.Graphs.inTree_link b z _).2 ht), zero_mul]
    · refine (hs a ⟨(p.1, p.2, a.1.2.2), ht⟩ k).congr fun z => ?_
      rw [hO, hO', if_pos rfl, if_pos hk]
      rfl
  · simp only [if_neg hk, tsum_zero]

/-! ## Left inverses -/

/-! ## `𝒞` and `𝒥` at `t = 0` -/

end YMFlow.Lib.SUChart
end
end

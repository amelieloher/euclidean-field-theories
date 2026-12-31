module

public import YMFlow.M3.Proofs.Retained.Lim
public import YMFlow.M3.Proofs.Retained.TorJ
public import YMFlow.Lib.Critical.RY6

/-!
# x.retained, stage E1: the joint labels along a sequence of tori

`jSys`: the labels of the fine and of the coarse links of the tori `(K.fineSide (Lc m), Lc m)` and of the pair of lattices, as a `Sys` in the
distances of the fine lattice; a coarse label `(y,i)` has the position `by`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open YMFlow.Lib.Torus (lft proj_lft lft_proj)

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.Lib.Critical

variable {N : ℕ} {ε : ℝ}

theorem cabs_coarse {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (a : Torus Lc) :
    CoordAbs.cabs ((b * a.val : ℕ) : Torus Lf) = b * CoordAbs.cabs a := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => by have := Lf.pos; rw [h, h0, zero_mul] at this; exact lt_irrefl _ this
  have e1 : ((b * a.val : ℕ) : Torus Lf) = (((b : ℤ) * ZMod.valMinAbs a : ℤ) : Torus Lf) := by
    have h1 : ((a.val : ℤ) : ZMod Lc) = ((ZMod.valMinAbs a : ℤ) : ZMod Lc) := by simp
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
    have h2 : (((b * a.val : ℕ) : ℤ) : ZMod Lf) = (((b : ℤ) * ZMod.valMinAbs a : ℤ) : ZMod Lf) := by
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ⟨k, ?_⟩
      rw [h]; push_cast; rw [← mul_sub, hk]; ring
    rw [← h2]; push_cast; rfl
  have e2 : ZMod.valMinAbs ((b * a.val : ℕ) : Torus Lf) = (b : ℤ) * ZMod.valMinAbs a := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨e1, ?_⟩
    have h1 := ZMod.valMinAbs_mem_Ioc a
    have hb' : (0 : ℤ) < b := by exact_mod_cast hb
    rw [h]
    refine ⟨?_, ?_⟩
    · have := mul_lt_mul_of_pos_left h1.1 hb'; push_cast; linarith
    · have := mul_le_mul_of_nonneg_left h1.2 hb'.le; push_cast; linarith
  show (ZMod.valMinAbs _).natAbs = b * (ZMod.valMinAbs a).natAbs
  rw [e2, Int.natAbs_mul, Int.natAbs_natCast]

theorem sup_mul_nat {ι : Type} {s : Finset ι} {b : ℕ} (hb : 0 < b) (f : ι → ℕ) : b * s.sup f = s.sup fun i => b * f i := by
  refine le_antisymm ?_ (Finset.sup_le fun i hi => Nat.mul_le_mul_left b (Finset.le_sup hi))
  rw [mul_comm, ← Nat.le_div_iff_mul_le hb]
  refine Finset.sup_le fun i hi => (Nat.le_div_iff_mul_le hb).2 ?_
  rw [mul_comm]
  exact Finset.le_sup (f := fun i => b * f i) hi

theorem pdist_coarsePt {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) : pdist (coarsePt h y) 0 = b * pdist y 0 := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => by have := Lf.pos; rw [h, h0, zero_mul] at this; exact lt_irrefl _ this
  unfold pdist
  rw [sup_mul_nat hb]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [Pi.zero_apply, Pi.zero_apply, sub_zero, sub_zero]
  exact cabs_coarse h _

theorem pdist_coarseZ0 (b : ℕ) (y : Pt ℤ) (hb : 0 < b) : pdist (coarseZ b y) 0 = b * pdist y 0 := by
  unfold pdist
  rw [sup_mul_nat hb]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [Pi.zero_apply, sub_zero, sub_zero]
  show (b * y i : ℤ).natAbs = b * (y i).natAbs
  rw [Int.natAbs_mul, Int.natAbs_natCast]

theorem coarsePt_proj {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (y : Pt ℤ) : coarsePt h (proj Lc y) = proj Lf (coarseZ b y) := by
  have := YMFlow.Lib.Taylor.coarsePt_add_proj h 0 y
  rwa [zero_add, YMFlow.Lib.Graphs.coarsePt_zero, zero_add] at this

/-- The position of a joint label. -/
def jPos (b : ℕ) : JLab N → Pt ℤ
  | (.inl e, _) => e.1
  | (.inr f, _) => coarseZ b f.1

variable (K : Construction N ε) {Lc : ℕ → ℕ+} (hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop)

/-- **The joint labels along a sequence of tori.** -/
def jSys : Sys (fS K Lc) (JLab N) fun m => JT K (Lc m) where
  pr m i := (Sum.map (projLink (fS K Lc m)) (projLink (Lc m)) i.1, i.2)
  lf m j := (Sum.map (fun e => (lft e.1, e.2)) (fun f => (lft f.1, f.2)) j.1, j.2)
  pr_lf m j := by
    obtain ⟨e | f, α⟩ := j
    · exact Prod.ext (congrArg Sum.inl (Prod.ext (proj_lft e.1) rfl)) rfl
    · exact Prod.ext (congrArg Sum.inr (Prod.ext (proj_lft f.1) rfl)) rfl
  lf_ev i := by
    obtain ⟨e | f, α⟩ := i
    · filter_upwards [lft_proj_ev (fS_tendsto K hL) e.1] with m hm
      exact Prod.ext (congrArg Sum.inl (Prod.ext hm rfl)) rfl
    · filter_upwards [lft_proj_ev hL f.1] with m hm
      exact Prod.ext (congrArg Sum.inr (Prod.ext hm rfl)) rfl
  pos := jPos K.b
  posT m j := match j with
    | (.inl e, _) => e.1
    | (.inr f, _) => coarsePt (fS_val K Lc m) f.1
  posT_pr m i := by
    obtain ⟨e | f, α⟩ := i
    · rfl
    · exact coarsePt_proj _ _
  lf_pos m j := by
    obtain ⟨e | f, α⟩ := j
    · exact pdist_lft _
    · show pdist (coarseZ K.b (lft f.1)) 0 = pdist (coarsePt _ f.1) 0
      rw [pdist_coarseZ0 _ _ (Lib.Misc.K_b_pos K), pdist_coarsePt, pdist_lft]
  sm a ha := by
    have h1 := (fSys N hL).sm a ha
    have hb := Lib.Misc.K_b_pos K
    have h2 : Summable fun i : FLab N => Real.exp (-(a * (pdist (coarseZ K.b i.1.1) 0 : ℝ))) :=
      Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun i => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
        (by rw [pdist_coarseZ0 _ _ hb]; exact_mod_cast Nat.le_mul_of_pos_left _ hb) ha.le))) h1
    have h3 : Summable (Sum.elim (fun i : FLab N => Real.exp (-(a * (pdist i.1.1 0 : ℝ))))
        fun i : FLab N => Real.exp (-(a * (pdist (coarseZ K.b i.1.1) 0 : ℝ)))) := (h1.hasSum.sum h2.hasSum).summable
    refine ((Equiv.sumProdDistrib (Link ℤ) (Link ℤ) (LieIdx N)).summable_iff.2 h3).congr fun i => ?_
    obtain ⟨e | f, α⟩ := i <;> rfl

@[simp] theorem jSys_pr_inl (m : ℕ) (e : Link ℤ) (α : LieIdx N) : (jSys K hL).pr m (.inl e, α) = (.inl (projLink (fS K Lc m) e), α) := rfl

@[simp] theorem jSys_pr_inr (m : ℕ) (f : Link ℤ) (α : LieIdx N) : (jSys K hL).pr m (.inr f, α) = (.inr (projLink (Lc m) f), α) := rfl

end YMFlow.M3.Proofs.Retained

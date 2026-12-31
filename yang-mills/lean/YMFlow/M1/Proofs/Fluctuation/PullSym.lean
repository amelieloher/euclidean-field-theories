module

public import YMFlow.M1.Proofs.Fluctuation.PartIII
public import YMFlow.M1.Defs.Family
public import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc13

/-!
# Point symmetries: the pulled fields, `T` commutes with them (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

/-- The pulled field `(σ*A)_e = s_e A_{σe}`. -/
def spull (σ : PointSym) (A : Field ℤ ℝ) : Field ℤ ℝ := fun e => Lib.LatticeSym.sg σ e * A (Lib.LatticeSym.linkMap σ e)

theorem papp_smul (σ : PointSym) (n : ℤ) (x : Pt ℤ) : Lib.Misc.papp σ (n • x) = n • Lib.Misc.papp σ x := by
  funext k; simp only [Lib.Misc.papp_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The point map as an additive map. -/
def pappHom (σ : PointSym) : Pt ℤ →+ Pt ℤ :=
  { toFun := Lib.Misc.papp σ, map_zero' := Lib.Misc.papp_zero σ, map_add' := Lib.Misc.papp_add σ }

theorem papp_sum (σ : PointSym) {ι : Type} (s : Finset ι) (c : ι → Pt ℤ) :
    Lib.Misc.papp σ (∑ k ∈ s, c k) = ∑ k ∈ s, Lib.Misc.papp σ (c k) :=
  map_sum (pappHom σ) c s

theorem papp_coarse (σ : PointSym) (b : ℕ) (y : Pt ℤ) :
    Lib.Misc.papp σ (coarseZ b y) = coarseZ b (Lib.Misc.papp σ y) := by
  funext k; simp only [Lib.Misc.papp_apply, coarseZ]; ring

/-- The flip of the image direction. -/
def fl (σ : PointSym) (i : Dir) : Bool := σ.2 (σ.1 i)

theorem papp_unit (σ : PointSym) (i : Dir) :
    Lib.Misc.papp σ (unit i) = (if fl σ i then -1 else 1) • unit (σ.1 i) := by
  funext k
  simp only [Lib.Misc.papp_apply, Pi.smul_apply, smul_eq_mul, Lib.Misc.unit_apply, fl]
  by_cases hk : k = σ.1 i
  · subst hk; simp
  · have : σ.1.symm k ≠ i := fun h => hk (by rw [← h]; simp)
    simp [hk, this]

theorem lmap_eq (σ : PointSym) (e : Link ℤ) :
    Lib.LatticeSym.linkMap σ e = if fl σ e.2 then (Lib.Misc.papp σ e.1 - unit (σ.1 e.2), σ.1 e.2) else (Lib.Misc.papp σ e.1, σ.1 e.2) := by
  unfold Lib.LatticeSym.linkMap Sym.applyLink fl Lib.Misc.papp
  simp only [PointSym.toSym]
  split_ifs <;> rfl

theorem lsgn_eq (σ : PointSym) (e : Link ℤ) : Lib.LatticeSym.sg σ e = if fl σ e.2 then -1 else 1 := by
  unfold Lib.LatticeSym.sg Sym.linkSign Sym.applyLink fl
  simp only [PointSym.toSym]
  split_ifs <;> simp_all

/-! ## The inverse symmetry -/

/-- The link map as a bijection. -/
def lmapE (σ : PointSym) : Link ℤ ≃ Link ℤ where
  toFun := Lib.LatticeSym.linkMap σ
  invFun := Lib.LatticeSym.linkMap (inversePointSym σ)
  left_inv := Lib.LatticeSym.lk_inv_lk σ
  right_inv e := by
    have := Lib.LatticeSym.lk_inv_lk (inversePointSym σ) e
    rwa [Lib.LatticeSym.inv_inv_PS] at this

theorem spull_spull (σ : PointSym) (A : Field ℤ ℝ) : spull (inversePointSym σ) (spull σ A) = A := by
  funext e
  simp only [spull, Lib.LatticeSym.sg_lk_inv, Lib.LatticeSym.lk_lk_inv]
  rw [← mul_assoc, Lib.LatticeSym.sg_sq, one_mul]

/-! ## `T` commutes with the point symmetries -/

theorem papp_mem_cube (σ : PointSym) (b : ℕ) {x : Pt ℤ} (hx : x ∈ centredCube b) :
    Lib.Misc.papp σ x ∈ centredCube b := by
  unfold centredCube at hx ⊢
  refine Fintype.mem_piFinset.2 fun k => ?_
  have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hx (σ.1.symm k))
  rw [Lib.Misc.papp_apply]
  refine Finset.mem_Icc.2 ?_
  split_ifs <;> constructor <;> linarith [h.1, h.2]

theorem sum_cube_pull (σ : PointSym) (b r : ℕ) (F : (Fin r → Pt ℤ) → ℝ) :
    ∑ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b), F (fun k => Lib.Misc.papp σ (c k)) =
      ∑ c ∈ Fintype.piFinset (fun _ : Fin r => centredCube b), F c := by
  refine Finset.sum_nbij' (fun c k => Lib.Misc.papp σ (c k)) (fun c k => Lib.Misc.papp (inversePointSym σ) (c k))
    (fun c hc => ?_) (fun c hc => ?_) (fun c _ => ?_) (fun c _ => ?_) (fun c _ => rfl)
  · exact Fintype.mem_piFinset.2 fun k => papp_mem_cube σ b (Fintype.mem_piFinset.1 hc k)
  · exact Fintype.mem_piFinset.2 fun k =>
      papp_mem_cube (inversePointSym σ) b (Fintype.mem_piFinset.1 hc k)
  · funext k; exact Lib.Misc.papp_inv σ (c k)
  · funext k
    have := Lib.Misc.papp_inv (inversePointSym σ) (c k)
    rwa [Lib.LatticeSym.inv_inv_PS] at this

theorem lsgn_dir (σ : PointSym) (x y : Pt ℤ) (i : Dir) : Lib.LatticeSym.sg σ (x, i) = Lib.LatticeSym.sg σ (y, i) := by
  rw [lsgn_eq, lsgn_eq]

theorem Tm_spull (σ : PointSym) (b r : ℕ) (A : Field ℤ ℝ) (f : Link ℤ) :
    TmapM b r (spull σ A) f = Lib.LatticeSym.sg σ f * TmapM b r A (Lib.LatticeSym.linkMap σ f) := by
  unfold TmapM
  simp only [smul_eq_mul, spull]
  rw [mul_left_comm]
  congr 1
  simp only [lsgn_dir σ _ f.1 f.2, ← Finset.mul_sum]
  congr 1
  have hJ : (Lib.LatticeSym.linkMap σ f).2 = σ.1 f.2 := Lib.LatticeSym.linkMap_snd σ f
  rw [hJ]
  conv_rhs => rw [← sum_cube_pull σ b r]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lmap_eq σ f]
  have hpt : ∀ j : ℕ, Lib.Misc.papp σ (coarseZ b f.1 + ∑ k, c k + (j : ℤ) • unit f.2) =
      coarseZ b (Lib.Misc.papp σ f.1) + ∑ k, Lib.Misc.papp σ (c k) +
        (j : ℤ) • ((if fl σ f.2 then -1 else 1) • unit (σ.1 f.2)) := by
    intro j
    rw [Lib.Misc.papp_add, Lib.Misc.papp_add, papp_coarse, papp_sum, papp_smul, papp_unit]
  by_cases h : fl σ f.2
  · simp only [h, if_true]
    have hl : ∀ j : ℕ, Lib.LatticeSym.linkMap σ (coarseZ b f.1 + ∑ k, c k + (j : ℤ) • unit f.2, f.2) =
        (coarseZ b (Lib.Misc.papp σ f.1) + ∑ k, Lib.Misc.papp σ (c k) - ((j : ℤ) + 1) • unit (σ.1 f.2), σ.1 f.2) := by
      intro j
      rw [lmap_eq]
      simp only [h, if_true, hpt]
      congr 1
      simp only [add_smul, one_smul, neg_smul, smul_neg]
      abel
    simp only [hl]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    congr 2
    have hc : (((b - 1 - j : ℕ) : ℤ)) = (b : ℤ) - 1 - j := by omega
    have hz : coarseZ b (Lib.Misc.papp σ f.1 - unit (σ.1 f.2)) =
        coarseZ b (Lib.Misc.papp σ f.1) - (b : ℤ) • unit (σ.1 f.2) := by
      funext l; simp only [coarseZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hc, hz]
    funext l; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [h, Bool.false_eq_true, if_false]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lmap_eq]
    simp only [h, Bool.false_eq_true, if_false, hpt, one_smul]

/-! ## `T̄` and the pulled fields -/

/-- The function `ψ_A`. -/
def chiP (p : BlockParams) (A : Field ℤ ℝ) (y : Pt ℤ) : ℝ :=
  ∑ f ∈ ballLinks (p.R₀ * p.b), p.ψ f * A (f.1 + coarseZ p.b y, f.2)

theorem Tb_split (p : BlockParams) (A : Field ℤ ℝ) : p.Tb A = TmapM p.b p.r A + grad (chiP p A) := by
  funext e
  simp only [BlockParams.Tb, TbarM, TmapM, chiP, grad, Link.tgt, smul_eq_mul, Pi.add_apply]

theorem spull_grad (σ : PointSym) (φ : Pt ℤ → ℝ) :
    spull σ (grad φ) = grad fun x => φ (Lib.Misc.papp σ x) := by
  funext e
  simp only [spull, grad, Link.tgt, lsgn_eq, lmap_eq]
  rw [Lib.Misc.papp_add, papp_unit]
  by_cases h : fl σ e.2
  · simp only [h, if_true, neg_one_smul, sub_add_cancel]
    ring_nf
  · simp [h]

theorem spull_add (σ : PointSym) (A A' : Field ℤ ℝ) : spull σ (A + A') = spull σ A + spull σ A' := by
  funext e; simp only [spull, Pi.add_apply]; ring

theorem spull_sub (σ : PointSym) (A A' : Field ℤ ℝ) : spull σ (A - A') = spull σ A - spull σ A' := by
  funext e; simp only [spull, Pi.sub_apply]; ring

theorem Tb_spull (p : BlockParams) (σ : PointSym) (A : Field ℤ ℝ) :
    p.Tb (spull σ A) = spull σ (p.Tb A) +
      grad (fun y => chiP p (spull σ A) y - chiP p A (Lib.Misc.papp σ y)) := by
  have h1 : TmapM p.b p.r (spull σ A) = spull σ (TmapM p.b p.r A) :=
    funext fun f => Tm_spull σ p.b p.r A f
  have h2 : TmapM p.b p.r A = p.Tb A - grad (chiP p A) := by rw [Tb_split]; abel
  rw [Tb_split, h1, h2, spull_sub, spull_grad]
  funext e
  simp only [Pi.add_apply, Pi.sub_apply, grad]
  ring

end YMFlow.M1.Fluctuation

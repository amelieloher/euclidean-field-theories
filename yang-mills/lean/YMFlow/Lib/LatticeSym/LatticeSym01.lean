module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Int.Lemmas
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Kernels

/-!
# YMFlow.Lib.LatticeSym.LatticeSym01

Library subject `LatticeSym`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.CondExp.Dist`
- `YMFlow.M1.Proofs.Fluctuation.Tb`
- `YMFlow.M1.Proofs.GradInv`
- `YMFlow.M1.Proofs.Lowest.Sym`
- `YMFlow.M1.Proofs.Normal.Sym`
- `YMFlow.M1.Proofs.Realise.Local`
- `YMFlow.M1.Proofs.Tail.Dist`
- `YMFlow.M1.Proofs.Uniform.Decay`
- `YMFlow.M2.Proofs.BypartsP.Sym`
- `YMFlow.M1.Proofs.Fluctuation.Decay`
- `YMFlow.M1.Proofs.Hessian.Geom`
- `YMFlow.M1.Proofs.Normal.Curl`
- `YMFlow.M1.Proofs.PolyZero.Dist`
- `YMFlow.M1.Proofs.Quadratic.Sym`
- `YMFlow.M1.Proofs.Scaling.Kernel`
- `YMFlow.M1.Proofs.TreePoly.Loop`
- `YMFlow.M1.Proofs.Normal.Torus`
- `YMFlow.M1.Proofs.Normal.CoverSym`
- `YMFlow.M1.Proofs.Fluctuation.Bounds`
- `YMFlow.M1.Proofs.Fluctuation.PartIVb`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.LatticeSym

variable {s : ℕ+}

theorem pdist_le_iff_CondExp {R : Type} [CommRing R] [CoordAbs R] (x y : Pt R) (r : ℕ) :
    pdist x y ≤ r ↔ ∀ i, CoordAbs.cabs (x i - y i) ≤ r := by
  unfold pdist
  simp [Finset.sup_le_iff]

theorem cabs_le_pdist {R : Type} [CommRing R] [CoordAbs R] (x y : Pt R) (i : Dir) :
    CoordAbs.cabs (x i - y i) ≤ pdist x y :=
  (YMFlow.Lib.LatticeSym.pdist_le_iff_CondExp x y _).1 le_rfl i

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow

theorem pdist_le_of {x y : Pt ℤ} {R : ℕ} (h : ∀ i, |x i - y i| ≤ (R : ℤ)) : pdist x y ≤ R := by
  unfold pdist
  refine Finset.sup_le fun i _ => ?_
  have := h i
  rw [abs_le] at this
  show (x i - y i).natAbs ≤ R
  omega

theorem abs_le_of_pdist_le {x y : Pt ℤ} {R : ℕ} (h : pdist x y ≤ R) (i : Dir) :
    |x i - y i| ≤ (R : ℤ) := by
  have h1 : (x i - y i).natAbs ≤ pdist x y := by
    unfold pdist
    exact Finset.le_sup (f := fun i => CoordAbs.cabs (x i - y i)) (Finset.mem_univ i)
  rw [abs_le]
  omega

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open scoped ENNReal NNReal
open _root_.YMFlow
variable {N : ℕ}

theorem pdist_tgt (e : Link ℤ) : pdist e.tgt 0 ≤ pdist e.1 0 + 1 := by
  unfold pdist
  refine Finset.sup_le fun j _ => ?_
  have h1 : CoordAbs.cabs ((e.1 - 0) j) ≤ Finset.univ.sup fun i => CoordAbs.cabs ((e.1 - 0) i) :=
    Finset.le_sup (f := fun i => CoordAbs.cabs ((e.1 - 0) i)) (Finset.mem_univ j)
  have h2 : (unit e.2 : Pt ℤ) j = 0 ∨ (unit e.2 : Pt ℤ) j = 1 := by
    by_cases h : j = e.2
    · right; subst h; simp [unit]
    · left; simp [unit, h]
  simp only [Link.tgt, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, sub_zero] at h1 ⊢
  change Int.natAbs _ ≤ _
  change Int.natAbs _ ≤ _ at h1
  omega

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open Filter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of `y ↦ g y a` for a function `g` with values in the continuous linear maps. -/
theorem fderiv_apply_const {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {g : E → F →L[ℝ] H} {x : E}
    (hg : DifferentiableAt ℝ g x) (a : F) (u : E) :
    fderiv ℝ (fun y => g y a) x u = fderiv ℝ g x u a := by
  have h := (ContinuousLinearMap.apply ℝ H a).hasFDerivAt.comp x hg.hasFDerivAt
  exact congrArg (fun L => L u) h.fderiv

/-- The derivative of `y ↦ g y w` for a function `g` with values in the multilinear maps. -/
theorem fderiv_multi_apply {n : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) G} {x : E}
    (hg : DifferentiableAt ℝ g x) (w : Fin n → E) (u : E) :
    fderiv ℝ (fun y => g y w) x u = fderiv ℝ g x u w := by
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) G w).hasFDerivAt.comp x
    hg.hasFDerivAt
  exact congrArg (fun L => L u) h.fderiv

/-- The second step of the recursion: `D^{m+2} f x v = D²(D^m f) x (v 0) (v 1) (tail (tail v))`. -/
theorem iteratedFDeriv_add_two_apply {m : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {x : E} (hf : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) f x) (v : Fin (m + 2) → E) :
    iteratedFDeriv ℝ (m + 2) f x v =
      fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ m f)) x (v 0) (v 1) (Fin.tail (Fin.tail v)) := by
  have hg : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (iteratedFDeriv ℝ m f) x :=
    hf.iteratedFDeriv_right (by norm_cast; omega)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ m f)) x :=
    (hg.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by norm_cast)
  have hg0 : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
    (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt (by norm_cast)
  have hg2 : DifferentiableAt ℝ (fun y => fderiv ℝ (iteratedFDeriv ℝ m f) y (v 1)) x :=
    hg1.clm_apply (differentiableAt_const _)
  rw [iteratedFDeriv_succ_apply_left, ← fderiv_multi_apply hg0]
  have : (fun y => iteratedFDeriv ℝ (m + 1) f y (Fin.tail v)) =
      fun y => fderiv ℝ (iteratedFDeriv ℝ m f) y (v 1) (Fin.tail (Fin.tail v)) := rfl
  rw [this, fderiv_multi_apply hg2, fderiv_apply_const hg1]

/-- Swapping the first two arguments of `D^{m+2} f x`. -/
theorem iteratedFDeriv_swap_zero_one {m : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {x : E} (hf : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) f x) (v : Fin (m + 2) → E) :
    iteratedFDeriv ℝ (m + 2) f x
      (v ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1))) (Fin.succ (0 : Fin (m + 1)))) =
      iteratedFDeriv ℝ (m + 2) f x v := by
  have hg : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (iteratedFDeriv ℝ m f) x :=
    hf.iteratedFDeriv_right (by norm_cast; omega)
  have hsym := (hg.isSymmSndFDerivAt (by simp)).eq
  rw [iteratedFDeriv_add_two_apply hf, iteratedFDeriv_add_two_apply hf]
  have h0 : (v ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1))) (Fin.succ (0 : Fin (m + 1)))) 0 = v 1 := by
    simp
  have h1 : (v ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1))) (Fin.succ (0 : Fin (m + 1)))) 1 = v 0 := by
    simp
  have h2 : Fin.tail (Fin.tail (v ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1)))
      (Fin.succ (0 : Fin (m + 1))))) = Fin.tail (Fin.tail v) := by
    funext i
    simp only [Fin.tail, Function.comp]
    congr 1
  rw [h0, h1, h2, hsym]

/-- The iterated derivative of a `C^n` function at a point is invariant under the permutations of
its arguments. -/
theorem iteratedFDeriv_comp_perm : ∀ (n : ℕ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → G) (x : E), ContDiffAt ℝ (n : WithTop ℕ∞) f x → ∀ (σ : Equiv.Perm (Fin n))
    (v : Fin n → E), iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v
  | 0, G, _, _, f, x, _, σ, v => by
      congr 1
      funext i
      exact i.elim0
  | n + 1, G, _, _, f, x, hf, σ, v => by
      have hmem : σ ∈ Submonoid.closure
          (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
      induction hmem using Submonoid.closure_induction generalizing v with
      | one => rfl
      | mul a b _ _ ha hb =>
        have : v ∘ ⇑(a * b) = (v ∘ ⇑a) ∘ ⇑b := rfl
        rw [this, hb, ha]
      | mem s hs =>
        obtain ⟨j, rfl⟩ := hs
        cases n with
        | zero => exact j.elim0
        | succ m =>
          refine Fin.cases ?_ (fun j' => ?_) j
          · exact iteratedFDeriv_swap_zero_one hf v
          · have hs : ∀ i : Fin (m + 1), (Equiv.swap (Fin.castSucc j'.succ) (Fin.succ j'.succ)) i.succ =
                (Equiv.swap j'.castSucc j'.succ i).succ := by
              intro i
              rw [← Fin.succ_castSucc]
              exact Fin.succ_injective _ |>.swap_apply _ _ _
            have h0 : (Equiv.swap (Fin.castSucc j'.succ) (Fin.succ j'.succ)) 0 = 0 := by
              refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> simp [Fin.ext_iff, Fin.val_succ]
            have htail : Fin.tail (v ∘ ⇑(Equiv.swap (Fin.castSucc j'.succ) (Fin.succ j'.succ))) =
                Fin.tail v ∘ ⇑(Equiv.swap j'.castSucc j'.succ) := by
              funext i
              show v ((Equiv.swap (Fin.castSucc j'.succ) (Fin.succ j'.succ)) i.succ) =
                v ((Equiv.swap j'.castSucc j'.succ i).succ)
              rw [hs i]
            have hev : ∀ᶠ y in nhds x, ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f y := by
              filter_upwards [hf.eventually (by simp)] with y hy
              exact hy.of_le (by norm_cast; omega)
            have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
              (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt
                (by norm_cast)
            rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
            simp only [Function.comp_apply, h0, htail]
            rw [← fderiv_multi_apply hdiff, ← fderiv_multi_apply hdiff]
            congr 1
            refine Filter.EventuallyEq.fderiv_eq ?_
            filter_upwards [hev] with y hy
            exact iteratedFDeriv_comp_perm (m + 1) f y hy _ _

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow

/-- `+1` if the symmetry keeps the orientation of the link, `-1` otherwise. -/
def sg (σ : PointSym) (e : Link ℤ) : ℝ := (σ.toSym : Sym ℤ).linkSign e

/-- The action on points. -/
def ap {R : Type} [CommRing R] (σ : PointSym) (x : Pt R) : Pt R := (σ.toSym : Sym R).apply x

/-- The symmetry "first `σ`, then `τ`". -/
def mulPS (τ σ : PointSym) : PointSym :=
  (σ.1.trans τ.1, fun k => xor (τ.2 k) (σ.2 (τ.1.symm k)))

/-- The identity symmetry. -/
def idPS : PointSym := (1, fun _ => false)

theorem ap_def {R : Type} [CommRing R] (σ : PointSym) (x : Pt R) (k : Dir) :
    ap σ x k = (if σ.2 k then -1 else 1) * x (σ.1.symm k) := by
  simp [ap, Sym.apply, Sym.sgn, PointSym.toSym]

theorem sg_def (σ : PointSym) (x : Pt ℤ) (i : Dir) :
    sg σ (x, i) = if σ.2 (σ.1 i) then -1 else 1 := by
  unfold sg Sym.linkSign
  simp only [Sym.applyLink, PointSym.toSym]
  split_ifs <;> simp_all

theorem ap_add {R : Type} [CommRing R] (σ : PointSym) (x y : Pt R) : ap σ (x + y) = ap σ x + ap σ y := by
  funext k
  simp only [ap_def, Pi.add_apply]
  ring

theorem ap_sub {R : Type} [CommRing R] (σ : PointSym) (x y : Pt R) : ap σ (x - y) = ap σ x - ap σ y := by
  funext k
  simp only [ap_def, Pi.sub_apply]
  ring

theorem ap_unit {R : Type} [CommRing R] (σ : PointSym) (i : Dir) :
    ap σ (unit i : Pt R) = (if σ.2 (σ.1 i) then (-1 : R) else 1) • (unit (σ.1 i) : Pt R) := by
  funext k
  simp only [ap_def, unit, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k = σ.1 i
  · subst hk
    simp
  · have : σ.1.symm k ≠ i := fun h => hk (by rw [← h]; simp)
    simp [hk, this]

theorem ap_mul {R : Type} [CommRing R] (τ σ : PointSym) (x : Pt R) : ap (mulPS τ σ) x = ap τ (ap σ x) := by
  funext k
  simp only [ap_def, mulPS, Equiv.symm_trans_apply]
  by_cases h1 : τ.2 k = true <;> by_cases h2 : σ.2 (τ.1.symm k) = true <;> simp [h1, h2]

theorem ap_id {R : Type} [CommRing R] (x : Pt R) : ap idPS x = x := by
  funext k
  simp [ap_def, idPS, Equiv.Perm.one_def]

theorem mulPS_inv (σ : PointSym) : mulPS (inversePointSym σ) σ = idPS := by
  refine Prod.ext (Equiv.ext fun i => by simp [mulPS, inversePointSym, idPS]) (funext fun k => ?_)
  simp [mulPS, inversePointSym, idPS]

theorem inv_mulPS (σ : PointSym) : mulPS σ (inversePointSym σ) = idPS := by
  refine Prod.ext (Equiv.ext fun i => by simp [mulPS, inversePointSym, idPS]) (funext fun k => ?_)
  simp [mulPS, inversePointSym, idPS]

theorem mulPS_perm (τ σ : PointSym) (i : Dir) : (mulPS τ σ).1 i = τ.1 (σ.1 i) := rfl

theorem mulPS_flip (τ σ : PointSym) (k : Dir) :
    (mulPS τ σ).2 k = xor (τ.2 k) (σ.2 (τ.1.symm k)) := rfl

theorem idPS_perm (i : Dir) : idPS.1 i = i := rfl

theorem idPS_flip (i : Dir) : idPS.2 i = false := rfl

theorem sg_id (e : Link ℤ) : sg idPS e = 1 := by
  obtain ⟨x, i⟩ := e
  simp [sg_def, idPS_perm, idPS_flip]

theorem sg_sq (σ : PointSym) (e : Link ℤ) : sg σ e * sg σ e = 1 := by
  obtain ⟨x, i⟩ := e
  rw [sg_def]
  split_ifs <;> simp

theorem sg_abs (σ : PointSym) (e : Link ℤ) : |sg σ e| = 1 := by
  obtain ⟨x, i⟩ := e
  rw [sg_def]
  split_ifs <;> simp

theorem sg_eq (σ : PointSym) (e : Link ℤ) : sg σ e = 1 ∨ sg σ e = -1 := by
  obtain ⟨x, i⟩ := e
  rw [sg_def]
  split_ifs <;> simp

theorem inv_inv_PS (σ : PointSym) : inversePointSym (inversePointSym σ) = σ := by
  refine Prod.ext (Equiv.ext fun i => by simp [inversePointSym]) (funext fun k => ?_)
  simp [inversePointSym]

/-- The vector subtracted from the image of a base point when the link is reversed. -/
def shiftv (σ : PointSym) (i : Dir) : Pt ℤ := if σ.2 (σ.1 i) then unit (σ.1 i) else 0

theorem natAbs_ap_le (σ : PointSym) (x : Pt ℤ) (k : Dir) :
    (ap σ x k).natAbs = (x (σ.1.symm k)).natAbs := by
  rw [ap_def]
  split_ifs <;> simp

theorem shiftv_diff (σ : PointSym) (i i' k : Dir) :
    ((shiftv σ i k - shiftv σ i' k : ℤ)).natAbs ≤ 1 := by
  unfold shiftv unit
  by_cases h1 : σ.2 (σ.1 i) = true <;> by_cases h2 : σ.2 (σ.1 i') = true <;>
    simp [h1, h2, Pi.single_apply] <;> split_ifs <;> omega

theorem pdist_le_iff (x y : Pt ℤ) (m : ℕ) : pdist x y ≤ m ↔ ∀ k, (x k - y k).natAbs ≤ m := by
  unfold pdist
  rw [Finset.sup_le_iff]
  simp [CoordAbs.cabs]

theorem natAbs_le_pdist (x y : Pt ℤ) (k : Dir) : (x k - y k).natAbs ≤ pdist x y :=
  (pdist_le_iff x y _).1 le_rfl k

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow
variable {L : ℕ+}

theorem pdist_comm (x y : Pt (Torus L)) : pdist x y = pdist y x := by
  have h : ∀ a b : Torus L, CoordAbs.cabs (a - b) = CoordAbs.cabs (b - a) := fun a b => by
    show (ZMod.valMinAbs (a - b)).natAbs = (ZMod.valMinAbs (b - a)).natAbs
    rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
  unfold pdist
  simp_rw [h (x _)]

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow
variable {L : ℕ+}
variable {L0 : ℕ+}

/-- The point `c·a` of the larger torus of side `L0 = c L` attached to a point `a` of the torus `L`. -/
def scl (c : ℕ) (L0 L : ℕ+) (a : Torus L) : Torus L0 := ((c * a.val : ℕ) : Torus L0)

theorem scl_congr {c : ℕ} (h : (L0 : ℕ) = c * L) (a : Torus L) (m : ℕ) (hm : (m : Torus L) = a) :
    scl c L0 L a = ((c * m : ℕ) : Torus L0) := by
  subst hm
  unfold scl
  rw [ZMod.natCast_eq_natCast_iff, ZMod.val_natCast, h]
  exact Nat.ModEq.mul_left' c (Nat.mod_modEq m L)

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

theorem side_zero {j : ℕ} (hj : F.Def j) : (F.side 0 : ℕ) = K.b ^ j * F.side j := by
  have h := hj.1
  simp only [Flow.side, sideAt, PNat.mk_coe]
  rw [← mul_assoc, ← pow_add]
  congr 2
  omega

theorem attachPt_eq (j : ℕ) (y : Pt (Torus (F.side j))) :
    F.attachPt j y = fun α => scl (K.b ^ j) (F.side 0) (F.side j) (y α) := rfl

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow
variable {L : ℕ+}

theorem cabs_le_pdist_Tail (x y : Pt (Torus L)) (α : Dir) :
    CoordAbs.cabs (x α - y α) ≤ pdist x y :=
  Finset.le_sup (f := fun i => CoordAbs.cabs (x i - y i)) (Finset.mem_univ α)

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow

theorem pdist_triangle (x y z : Pt ℤ) : pdist x z ≤ pdist x y + pdist y z := by
  rw [pdist_le_iff]
  intro k
  have h := Int.natAbs_add_le (x k - y k) (y k - z k)
  rw [show x k - y k + (y k - z k) = x k - z k by ring] at h
  exact h.trans (Nat.add_le_add (natAbs_le_pdist x y k) (natAbs_le_pdist y z k))

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open Filter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_iteratedFDeriv_apply {f : E → ℝ} {x : E} {n : ℕ}
    (hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x) (v : E) (u : Fin n → E) :
    fderiv ℝ (iteratedFDeriv ℝ n f) x v u = fderiv ℝ (fun y => iteratedFDeriv ℝ n f y u) x v := by
  have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ u).hasFDerivAt.comp x
    hd.hasFDerivAt).fderiv
  have e : (fun y => iteratedFDeriv ℝ n f y u) =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ u) ∘ iteratedFDeriv ℝ n f := rfl
  rw [e, h]
  rfl

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open scoped ENNReal NNReal
open YMFlow

theorem natAbs_le_pdist_Fluctuation (x : Pt ℤ) (i : Dir) : ((x i).natAbs : ℝ) ≤ (pdist x 0 : ℝ) := by
  have : (x i).natAbs ≤ pdist x 0 := by
    unfold pdist
    have := Finset.le_sup (f := fun i => CoordAbs.cabs (x i - (0 : Pt ℤ) i)) (Finset.mem_univ i)
    exact le_trans (by simp [CoordAbs.cabs]) this
  exact_mod_cast this

theorem pdist_sub_zero (x y : Pt ℤ) : pdist (x - y) 0 = pdist x y := by
  unfold pdist; simp

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

variable {b : ℕ} {Lc Lf : ℕ+}

theorem natAbs_valMinAbs_le {L : ℕ+} {x y : Pt (Torus L)} {n : ℕ} (h : pdist x y ≤ n) (α : Dir) :
    (ZMod.valMinAbs (x α - y α)).natAbs ≤ n := by
  refine le_trans ?_ h
  exact Finset.le_sup (f := fun i => CoordAbs.cabs (x i - y i)) (Finset.mem_univ α)

theorem exists_lift {L : ℕ+} {x o : Pt (Torus L)} {n : ℕ} (h : pdist x o ≤ n) :
    ∃ z : Pt ℤ, (∀ α, |z α| ≤ (n : ℤ)) ∧ x = o + proj L z := by
  refine ⟨fun α => ZMod.valMinAbs (x α - o α), fun α => ?_, ?_⟩
  · have := natAbs_valMinAbs_le h α
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  · funext α
    simp only [Pi.add_apply, proj, ZMod.coe_valMinAbs]
    ring

theorem inCube_of_pdist {L : ℕ+} {x o : Pt (Torus L)} {R : ℕ} (h : pdist x o ≤ R) :
    InCubeT o R x := exists_lift h

theorem proj_add_unit {L : ℕ+} (z : Pt ℤ) (i : Dir) :
    proj L (z + unit i) = proj L z + unit i := by
  funext α
  by_cases hα : α = i <;> simp [proj, unit, hα]

theorem linkOfCube_of_pdist {L : ℕ+} {o : Pt (Torus L)} {R : ℕ} {e : Link (Torus L)}
    (h : pdist e.1 o + 1 ≤ R) : LinkOfCubeT o R e := by
  obtain ⟨z, hz, hx⟩ := exists_lift (Nat.le_refl (pdist e.1 o))
  refine ⟨inCube_of_pdist (by omega), (z + unit e.2 : Pt ℤ), fun α => ?_, ?_⟩
  · have h1 := hz α
    have h2 : |(unit e.2 : Pt ℤ) α| ≤ 1 := by
      by_cases hα : α = e.2 <;> simp [unit, hα]
    calc |((z + unit e.2 : Pt ℤ) α)| ≤ |z α| + |(unit e.2 : Pt ℤ) α| := abs_add_le _ _
      _ ≤ (R : ℤ) := by
        have : ((pdist e.1 o : ℕ) : ℤ) + 1 ≤ R := by exact_mod_cast h
        linarith
  · unfold Link.tgt
    rw [hx, proj_add_unit]
    abel

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow

theorem ap_inv_ap {R : Type} [CommRing R] (σ : PointSym) (x : Pt R) : ap σ (ap (inversePointSym σ) x) = x := by
  rw [← ap_mul, inv_mulPS, ap_id]

theorem ap_ap_inv {R : Type} [CommRing R] (σ : PointSym) (x : Pt R) : ap (inversePointSym σ) (ap σ x) = x := by
  rw [← ap_mul, mulPS_inv, ap_id]

theorem ap_zero' (σ : PointSym) : ap σ (0 : Pt ℤ) = 0 := by
  funext k; simp [ap_def]

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow
variable {L : ℕ+}

theorem pdist_le_iff_PolyZero (x y : Pt (Torus L)) (n : ℕ) :
    pdist x y ≤ n ↔ ∀ i, CoordAbs.cabs (x i - y i) ≤ n :=
  Finset.sup_le_iff.trans (by simp)

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow

/-- The base link of the image of the link `e`. -/
def linkMap (σ : PointSym) (e : Link ℤ) : Link ℤ := ((σ.toSym : Sym ℤ).applyLink e).1

theorem lk_def (σ : PointSym) (x : Pt ℤ) (i : Dir) :
    YMFlow.Lib.LatticeSym.linkMap σ (x, i) = (if σ.2 (σ.1 i) then (ap σ x - unit (σ.1 i), σ.1 i) else (ap σ x, σ.1 i)) := by
  unfold YMFlow.Lib.LatticeSym.linkMap
  simp only [Sym.applyLink, ap, PointSym.toSym]
  split_ifs <;> rfl

theorem lk_mul (τ σ : PointSym) (e : Link ℤ) : YMFlow.Lib.LatticeSym.linkMap (mulPS τ σ) e = YMFlow.Lib.LatticeSym.linkMap τ (YMFlow.Lib.LatticeSym.linkMap σ e) := by
  obtain ⟨x, i⟩ := e
  by_cases h1 : σ.2 (σ.1 i) = true <;> by_cases h2 : τ.2 (τ.1 (σ.1 i)) = true <;>
    simp [lk_def, mulPS_perm, mulPS_flip, h1, h2, ap_mul, ap_sub, ap_unit]

theorem sg_mul (τ σ : PointSym) (e : Link ℤ) :
    sg (mulPS τ σ) e = sg σ e * sg τ (YMFlow.Lib.LatticeSym.linkMap σ e) := by
  obtain ⟨x, i⟩ := e
  have hl : YMFlow.Lib.LatticeSym.linkMap σ (x, i) = (if σ.2 (σ.1 i) then (ap σ x - unit (σ.1 i), σ.1 i) else (ap σ x, σ.1 i)) :=
    lk_def σ x i
  have h2 : ∀ y : Pt ℤ, sg τ (y, σ.1 i) = if τ.2 (τ.1 (σ.1 i)) then -1 else 1 := fun y => sg_def τ y _
  by_cases h1 : σ.2 (σ.1 i) = true
  · rw [hl, if_pos h1, h2, sg_def, sg_def]
    simp only [mulPS_perm, mulPS_flip, Equiv.symm_apply_apply, h1]
    cases τ.2 (τ.1 (σ.1 i)) <;> simp
  · rw [hl, if_neg h1, h2, sg_def, sg_def]
    simp only [mulPS_perm, mulPS_flip, Equiv.symm_apply_apply]
    cases hσ : σ.2 (σ.1 i) <;> cases τ.2 (τ.1 (σ.1 i)) <;> simp_all

theorem lk_id (e : Link ℤ) : YMFlow.Lib.LatticeSym.linkMap idPS e = e := by
  obtain ⟨x, i⟩ := e
  simp [lk_def, idPS_perm, idPS_flip, ap_id]

theorem lk_inv_lk (σ : PointSym) (e : Link ℤ) : YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) (YMFlow.Lib.LatticeSym.linkMap σ e) = e := by
  rw [← lk_mul, mulPS_inv, lk_id]

theorem lk_lk_inv (σ : PointSym) (e : Link ℤ) : YMFlow.Lib.LatticeSym.linkMap σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e) = e := by
  rw [← lk_mul, inv_mulPS, lk_id]

theorem sg_inv_lk (σ : PointSym) (e : Link ℤ) : sg (inversePointSym σ) (YMFlow.Lib.LatticeSym.linkMap σ e) = sg σ e := by
  have h := sg_mul (inversePointSym σ) σ e
  rw [mulPS_inv, sg_id] at h
  have h2 := sg_sq σ e
  linear_combination (-(sg (inversePointSym σ) (YMFlow.Lib.LatticeSym.linkMap σ e))) * h2 + (-(sg σ e)) * h

theorem lk_injective (σ : PointSym) : Function.Injective (YMFlow.Lib.LatticeSym.linkMap σ) :=
  Function.LeftInverse.injective (lk_inv_lk σ)

theorem pull_eq {G : Type} [Group G] (σ : PointSym) (U : Field ℤ G) (e : Link ℤ) :
    (σ.toSym : Sym ℤ).pull U e = if sg σ e = 1 then U (YMFlow.Lib.LatticeSym.linkMap σ e) else (U (YMFlow.Lib.LatticeSym.linkMap σ e))⁻¹ := by
  obtain ⟨x, i⟩ := e
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  simp only [Sym.pull, YMFlow.Lib.LatticeSym.linkMap, sg_def, Sym.applyLink, PointSym.toSym]
  split_ifs <;> simp_all

theorem pull_mul {G : Type} [Group G] (τ σ : PointSym) (U : Field ℤ G) :
    ((mulPS τ σ).toSym : Sym ℤ).pull U =
      (σ.toSym : Sym ℤ).pull ((τ.toSym : Sym ℤ).pull U) := by
  funext e
  simp only [pull_eq, lk_mul, sg_mul]
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases sg_eq σ e with h1 | h1 <;> rcases sg_eq τ (YMFlow.Lib.LatticeSym.linkMap σ e) with h2 | h2 <;>
    simp [h1, h2, hne]

theorem pull_one' {G : Type} [Group G] (σ : PointSym) :
    (σ.toSym : Sym ℤ).pull (1 : Field ℤ G) = 1 := by
  funext e
  simp [pull_eq]

theorem imageSet_eq (σ : PointSym) (Y : Finset (Link ℤ)) : σ.imageSet Y = Y.image (YMFlow.Lib.LatticeSym.linkMap σ) := rfl

theorem mem_imageSet (σ : PointSym) (Y : Finset (Link ℤ)) (f : Link ℤ) :
    f ∈ σ.imageSet Y ↔ YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) f ∈ Y := by
  rw [imageSet_eq, Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rwa [lk_inv_lk]
  · intro h
    exact ⟨_, h, lk_lk_inv σ f⟩

theorem imageSet_inv_imageSet (σ : PointSym) (Y : Finset (Link ℤ)) :
    (inversePointSym σ).imageSet (σ.imageSet Y) = Y := by
  ext f
  rw [mem_imageSet, inv_inv_PS, mem_imageSet, lk_inv_lk]

theorem imageSet_imageSet_inv (σ : PointSym) (Y : Finset (Link ℤ)) :
    σ.imageSet ((inversePointSym σ).imageSet Y) = Y := by
  have h := imageSet_inv_imageSet (inversePointSym σ) Y
  rwa [inv_inv_PS] at h

theorem card_imageSet (σ : PointSym) (Y : Finset (Link ℤ)) : (σ.imageSet Y).card = Y.card :=
  Finset.card_image_of_injective _ (lk_injective σ)

/-- `Y ↦ σ·Y` is a bijection of the finite sets of links. -/
def setEquiv (σ : PointSym) : Finset (Link ℤ) ≃ Finset (Link ℤ) where
  toFun := σ.imageSet
  invFun := (inversePointSym σ).imageSet
  left_inv := imageSet_inv_imageSet σ
  right_inv := imageSet_imageSet_inv σ

theorem imageSet_mul (τ σ : PointSym) (Y : Finset (Link ℤ)) :
    (mulPS τ σ).imageSet Y = τ.imageSet (σ.imageSet Y) := by
  simp only [imageSet_eq, Finset.image_image]
  congr 1
  funext e
  exact lk_mul τ σ e

theorem lk_base (σ : PointSym) (e : Link ℤ) : (YMFlow.Lib.LatticeSym.linkMap σ e).1 = ap σ e.1 - shiftv σ e.2 := by
  obtain ⟨x, i⟩ := e
  rw [lk_def]
  unfold shiftv
  split_ifs <;> simp

theorem lk_pdist (σ : PointSym) (e f : Link ℤ) :
    pdist (YMFlow.Lib.LatticeSym.linkMap σ e).1 (YMFlow.Lib.LatticeSym.linkMap σ f).1 ≤ pdist e.1 f.1 + 1 := by
  rw [pdist_le_iff]
  intro k
  have h1 := shiftv_diff σ e.2 f.2 k
  have h2 := natAbs_le_pdist e.1 f.1 (σ.1.symm k)
  have h3 : (ap σ e.1 k - ap σ f.1 k).natAbs = (e.1 (σ.1.symm k) - f.1 (σ.1.symm k)).natAbs := by
    simp only [ap_def]
    split_ifs <;> simp
    omega
  rw [lk_base, lk_base]
  simp only [Pi.sub_apply]
  omega

theorem lk_pdist0 (σ : PointSym) (e : Link ℤ) :
    pdist (YMFlow.Lib.LatticeSym.linkMap σ e).1 0 ≤ pdist e.1 0 + 1 := by
  rw [pdist_le_iff]
  intro k
  have h2 := natAbs_le_pdist e.1 0 (σ.1.symm k)
  have h3 : (ap σ e.1 k).natAbs = (e.1 (σ.1.symm k)).natAbs := natAbs_ap_le σ _ k
  have h4 : ((shiftv σ e.2 k : ℤ)).natAbs ≤ 1 := by
    have := shiftv_diff σ e.2 e.2 k
    unfold shiftv unit
    by_cases h1 : σ.2 (σ.1 e.2) = true
    · simp only [h1, if_true, Pi.single_apply]
      split_ifs <;> omega
    · simp [h1]
  rw [lk_base]
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero] at h2 ⊢
  omega

theorem dOrigin_imageSet_le (σ : PointSym) (Y : Finset (Link ℤ)) :
    dOrigin (σ.imageSet Y) ≤ dOrigin Y + 1 := by
  unfold dOrigin
  refine max_le ?_ ?_
  · unfold sdiam
    refine Finset.sup_le fun ee hee => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hee
    rw [imageSet_eq, Finset.mem_image] at h1 h2
    obtain ⟨e, he, h1⟩ := h1
    obtain ⟨f, hf, h2⟩ := h2
    rw [← h1, ← h2]
    have h1 : ldist e f ≤ max (Finset.sup (Y ×ˢ Y) fun ee => ldist ee.1 ee.2)
        (Y.sup fun e => pdist e.1 0) :=
      le_max_of_le_left (Finset.le_sup (f := fun ee : Link ℤ × Link ℤ => ldist ee.1 ee.2)
        (show (e, f) ∈ Y ×ˢ Y from Finset.mem_product.2 ⟨he, hf⟩))
    have := lk_pdist σ e f
    unfold ldist at h1 ⊢
    omega
  · refine Finset.sup_le fun f hf => ?_
    rw [imageSet_eq, Finset.mem_image] at hf
    obtain ⟨e, he, rfl⟩ := hf
    unfold sdiam
    have h1 : pdist e.1 0 ≤ max (Finset.sup (Y ×ˢ Y) fun ee => ldist ee.1 ee.2)
        (Y.sup fun e => pdist e.1 0) :=
      le_max_of_le_right (Finset.le_sup (f := fun e : Link ℤ => pdist e.1 0) he)
    have := lk_pdist0 σ e
    omega

theorem pull_gaugeAct {N : ℕ} (σ : PointSym) (g : Gauge ℤ N) (U : Field ℤ (SU N)) :
    (σ.toSym : Sym ℤ).pull (gaugeAct g U) =
      gaugeAct (fun x : Pt ℤ => g (ap σ x)) ((σ.toSym : Sym ℤ).pull U) := by
  funext e
  obtain ⟨x, i⟩ := e
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  have hl := lk_def σ x i
  have hs := sg_def σ x i
  have hu := ap_unit (R := ℤ) σ i
  rw [pull_eq]
  simp only [gaugeAct, pull_eq, Link.tgt, hl, hs]
  by_cases h : σ.2 (σ.1 i) = true
  · simp only [h, if_true, hne, if_false, mul_inv_rev, inv_inv, ap_add, hu]
    simp [mul_assoc, sub_eq_add_neg]
  · simp only [h, ap_add, hu]
    simp [mul_assoc]

theorem linkMap_snd (σ : PointSym) (e : Link ℤ) : (linkMap σ e).2 = σ.1 e.2 := by
  by_cases h : σ.2 (σ.1 e.2) <;> simp [linkMap, Sym.applyLink, PointSym.toSym, h]

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open scoped ENNReal
open YMFlow

theorem pdist_le_coarse_Scaling {b : ℕ} (hb : 1 ≤ b) (y : Pt ℤ) : pdist y 0 ≤ pdist (coarseZ b y) 0 := by
  unfold pdist
  refine Finset.sup_le fun i _ => ?_
  refine le_trans ?_ (Finset.le_sup (f := fun i => CoordAbs.cabs (coarseZ b y i - (0 : Pt ℤ) i))
    (Finset.mem_univ i))
  simp only [CoordAbs.cabs, coarseZ, Pi.zero_apply, sub_zero, Int.natAbs_mul, Int.natAbs_natCast]
  nlinarith [Nat.zero_le (y i).natAbs]

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow
variable {N : ℕ}

theorem inCube_mono {o : Pt ℤ} {r r' : ℕ} {z : Pt ℤ} (h : InCube o r z) (hr : r ≤ r') :
    InCube o r' z := fun α => (h α).trans (by exact_mod_cast hr)

theorem inCube_pdist (z : Pt ℤ) : InCube 0 (pdist z 0) z := by
  intro α
  have h : CoordAbs.cabs ((z - 0) α) ≤ pdist z 0 :=
    Finset.le_sup (f := fun i => CoordAbs.cabs ((z - 0) i)) (Finset.mem_univ α)
  have h2 : (z α - (0 : Pt ℤ) α).natAbs ≤ pdist z 0 := h
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2

theorem inCube_add_unit {r : ℕ} {z : Pt ℤ} (h : InCube 0 r z) (i : Dir) :
    InCube 0 (r + 1) (z + unit i) := by
  intro α
  have h1 := h α
  have h2 : |(unit i : Pt ℤ) α| ≤ 1 := by
    simp only [unit, Pi.single_apply]
    split_ifs <;> simp
  have h3 : |(z + (unit i : Pt ℤ)) α - (0 : Pt ℤ) α| ≤
      |z α - (0 : Pt ℤ) α| + |(unit i : Pt ℤ) α| := by
    simp only [Pi.add_apply, Pi.zero_apply, sub_zero]
    exact abs_add_le _ _
  push_cast
  linarith

theorem le_pdist_of_not_inBox {R : ℕ} {e : Link ℤ} (h : ¬ InBox R e) : R ≤ pdist e.1 0 := by
  by_contra hlt
  push Not at hlt
  refine h ⟨inCube_mono (inCube_pdist e.1) hlt.le, ?_⟩
  exact inCube_mono (inCube_add_unit (inCube_pdist e.1) e.2) hlt

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ}

theorem applyLink_gen {R : Type} [CommRing R] (σ : PointSym) (x : Pt R) (i : Dir) :
    (σ.toSym : Sym R).applyLink (x, i) =
      if σ.2 (σ.1 i) then ((ap σ x - unit (σ.1 i), σ.1 i), false) else ((ap σ x, σ.1 i), true) := by
  simp only [Sym.applyLink, ap, PointSym.toSym]

theorem proj_ap (L : ℕ+) (σ : PointSym) (x : Pt ℤ) : proj L (ap σ x) = ap σ (proj L x) := by
  funext k
  simp only [proj, ap_def]
  split_ifs <;> simp

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem mulPS_assoc (σ τ ρ : PointSym) : mulPS (mulPS σ τ) ρ = mulPS σ (mulPS τ ρ) := by
  refine Prod.ext rfl (funext fun k => ?_)
  simp only [mulPS, Equiv.symm_trans_apply, Bool.xor_assoc]

theorem mulPS_idPS (σ : PointSym) : mulPS σ idPS = σ := by
  refine Prod.ext (Equiv.ext fun i => rfl) (funext fun k => ?_)
  simp [mulPS, idPS]

theorem sg_lk_inv (σ : PointSym) (e : Link ℤ) :
    sg σ (YMFlow.Lib.LatticeSym.linkMap (inversePointSym σ) e) = sg (inversePointSym σ) e := by
  have := sg_inv_lk (inversePointSym σ) e
  rwa [inv_inv_PS] at this

theorem tsum_cml_apply {ι : Type} {l : ℕ} {f : ι → ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ}
    (hf : Summable f) (Z : Fin l → Lie N) : (∑' i, f i) Z = ∑' i, f i Z :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => Lie N) ℝ Z).map_tsum hf

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open scoped ENNReal NNReal
open YMFlow

theorem pdist_comm' (x y : Pt ℤ) : pdist x y = pdist y x :=
  ldist_comm ((x, 0) : Link ℤ) (y, 0)

theorem pdist_self' (x : Pt ℤ) : pdist x x = 0 :=
  Nat.le_zero.1 (pdist_le_of fun i => by simp)

theorem pdist_le_coarse {b : ℕ} (hb : 1 ≤ b) (x y : Pt ℤ) :
    pdist x y ≤ pdist (coarseZ b x) (coarseZ b y) := by
  refine pdist_le_of fun i => ?_
  have h := abs_le_of_pdist_le (le_refl (pdist (coarseZ b x) (coarseZ b y))) i
  refine le_trans ?_ h
  simp only [coarseZ]
  rw [← mul_sub, abs_mul]
  have : (1 : ℤ) ≤ |(b : ℤ)| := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hb
  nlinarith [abs_nonneg (x i - y i)]

end YMFlow.Lib.LatticeSym

namespace YMFlow.Lib.LatticeSym

open YMFlow

theorem pdist_coarse_zero (b : ℕ) : coarseZ b (0 : Pt ℤ) = 0 := by
  funext i; simp [coarseZ]

end YMFlow.Lib.LatticeSym

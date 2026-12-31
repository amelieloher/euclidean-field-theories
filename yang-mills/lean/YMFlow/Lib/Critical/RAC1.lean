module

public import YMFlow.Paper.Defs.AppBGraph
public import YMFlow.Paper.Defs.S11Crit
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.Lib.Taylor.Taylor29
public import YMFlow.Lib.Critical.RY1
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Taylor.Taylor21
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Torus.Torus06
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Ward.RL1
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Critical.Critical03
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.M1.Defs.Event
public import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Critical.RY4
public import YMFlow.Lib.Poly.Poly02
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import YMFlow.Lib.Critical.RY3
public import YMFlow.Lib.Critical.RY2
public import YMFlow.Lib.Laplace.RQ12
public import YMFlow.Paper.Defs.AppBGraph2
public import YMFlow.M2.Statements.Heat
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Critical.RY6
public import YMFlow.Lib.Laplace.Laplace03
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import YMFlow.Lib.Critical.RY5
public import YMFlow.Lib.Ward.Ward06
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Taylor.RY1

/-!
# YMFlow.Lib.Critical.RAC1

Library subject `Critical`: shared declarations
and the proof declarations they need, copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.FieldEnergyS.KerFL`
- `YMFlow.M3.Proofs.FieldEnergyS.Multi`
- `YMFlow.M3.Proofs.FieldEnergyS.Near`
- `YMFlow.M3.Proofs.FieldEnergyS.Clause9`
- `YMFlow.M3.Proofs.FieldEnergyS.Leib`
- `YMFlow.M3.Proofs.FieldEnergyS.DecayN`
- `YMFlow.M3.Proofs.FieldEnergyS.DecayP`
- `YMFlow.M3.Proofs.FieldEnergyS.InsPi`
- `YMFlow.M3.Proofs.FieldEnergyS.Loc`
- `YMFlow.M3.Proofs.FieldEnergyS.ClauseAll`
- `YMFlow.M3.Proofs.FieldEnergyS.Sites`
- `YMFlow.M3.Proofs.FieldEnergyS.InsT`
- `YMFlow.M3.Proofs.FieldEnergyS.LineT`
- `YMFlow.M3.Proofs.FieldEnergyS.Star`
- `YMFlow.M3.Proofs.FieldEnergyS.VData`
-/

@[expose] public section

noncomputable section

-- from `YMFlow.M3.Proofs.FieldEnergyS.KerFL`
section

open Filter Set

namespace YMFlow.Lib.Critical

variable {b N : ℕ}

/-- The number of free coordinates at a point, at most. -/
def cF (N : ℕ) : ℝ := (∑ _d : Dir, (1 : ℝ)) * ∑ _α : LieIdx N, (1 : ℝ)

/-- Sums over the links of a function of the base point. -/
theorem hasSum_link {φ : Pt ℤ → ℝ} (h0 : ∀ x, 0 ≤ φ x) (hs : Summable φ) :
    HasSum (fun y : Pt ℤ × Dir => φ y.1) ((∑' x, φ x) * ∑ _d : Dir, (1 : ℝ)) := by
  have hD : HasSum (fun _ : Dir => (1 : ℝ)) (∑ _d : Dir, (1 : ℝ)) := hasSum_fintype _
  have h1s : Summable fun y : Pt ℤ × Dir => φ y.1 * 1 :=
    Summable.mul_of_nonneg (f := φ) (g := fun _ : Dir => (1 : ℝ)) hs hD.summable (fun x => h0 x)
      (fun _ => zero_le_one)
  have h1 : HasSum (fun y : Pt ℤ × Dir => φ y.1 * 1) ((∑' x, φ x) * ∑ _d : Dir, (1 : ℝ)) :=
    HasSum.mul (f := φ) (g := fun _ : Dir => (1 : ℝ)) hs.hasSum hD h1s
  have he : (fun y : Pt ℤ × Dir => φ y.1 * 1) = fun y => φ y.1 := by funext y; rw [mul_one]
  rwa [he] at h1

/-- Sums over the field labels of a function of the base point. -/
theorem hasSum_lab {φ : Pt ℤ → ℝ} (h0 : ∀ x, 0 ≤ φ x) (hs : Summable φ) :
    HasSum (fun z : (Pt ℤ × Dir) × LieIdx N => φ z.1.1) ((∑' x, φ x) * cF N) := by
  have hL : HasSum (fun _ : LieIdx N => (1 : ℝ)) (∑ _α : LieIdx N, (1 : ℝ)) := hasSum_fintype _
  have h1 := hasSum_link h0 hs
  have h2s : Summable fun z : (Pt ℤ × Dir) × LieIdx N => φ z.1.1 * 1 :=
    Summable.mul_of_nonneg (f := fun y : Pt ℤ × Dir => φ y.1) (g := fun _ : LieIdx N => (1 : ℝ)) h1.summable
      hL.summable (fun y => h0 y.1) (fun _ => zero_le_one)
  have h2 : HasSum (fun z : (Pt ℤ × Dir) × LieIdx N => φ z.1.1 * 1)
      ((∑' x, φ x) * (∑ _d : Dir, (1 : ℝ)) * ∑ _α : LieIdx N, (1 : ℝ)) :=
    HasSum.mul (f := fun y : Pt ℤ × Dir => φ y.1) (g := fun _ : LieIdx N => (1 : ℝ)) h1 hL h2s
  have he : (fun z : (Pt ℤ × Dir) × LieIdx N => φ z.1.1 * 1) = fun z => φ z.1.1 := by
    funext z; rw [mul_one]
  rw [he, mul_assoc] at h2
  exact h2

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.Multi`
section

namespace YMFlow.Lib.Critical

variable {N : ℕ} {R : Type} [DecidableEq R]

/-- The iterated derivative of `f ∘ g`, `g` linear, when `f` is `C^n` at `g x` (only there). -/
theorem iteratedFDeriv_comp_right_at {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (g : G →L[ℝ] E) {f : E → ℝ} {n : ℕ} {x : G}
    (hf : ContDiffAt ℝ n f (g x)) :
    iteratedFDeriv ℝ n (f ∘ g) x = (iteratedFDeriv ℝ n f (g x)).compContinuousLinearMap fun _ => g := by
  obtain ⟨u, hu, hxu, hfu⟩ := hf.contDiffOn' le_rfl (by simp)
  replace hfu : ContDiffOn ℝ n f u := by simpa using hfu
  have hpre : IsOpen (g ⁻¹' u) := hu.preimage g.continuous
  rw [← iteratedFDerivWithin_of_isOpen n hpre hxu, ← iteratedFDerivWithin_of_isOpen n hu hxu]
  exact g.iteratedFDerivWithin_comp_right hfu hu.uniqueDiffOn hpre.uniqueDiffOn hxu le_rfl

private theorem slice_sum_eq {k : ℕ} (es : Fin k → Link R) (t : Fin k → ℝ) (w : Fin k → LieIdx N → ℝ) :
    ∑ p : Fin k × LieIdx N, (w p.1 p.2 * t p.1) • atLink (es p.1) (lieBasis N p.2) =
      ∑ r, t r • atLink (es r) (∑ α, w r α • lieBasis N α) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  funext e
  simp only [Finset.sum_apply, Pi.smul_apply, atLink]
  by_cases he : e = es r
  · subst he
    simp only [Pi.single_eq_same, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun α _ => by rw [mul_comm]
  · simp [Pi.single_eq_of_ne he]

/-- The big slice over all pairs (slot, basis index). -/
private def bigG (F : Field R (Lie N) → ℝ) (A : Field R (Lie N)) {k m : ℕ} (es : Fin k → Link R)
    (eqv : Fin m ≃ Fin k × LieIdx N) (s : Fin m → ℝ) : ℝ :=
  F (A + ∑ j, s j • atLink (es (eqv j).1) (lieBasis N (eqv j).2))

/-- The linear map from a slice of `k` slots into the big slice, with the coefficients `w`. -/
private def bigL {k m : ℕ} (eqv : Fin m ≃ Fin k × LieIdx N) (w : Fin k → LieIdx N → ℝ) :
    (Fin k → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun j => w (eqv j).1 (eqv j).2 • ContinuousLinearMap.proj (eqv j).1

private theorem bigL_apply {k m : ℕ} (eqv : Fin m ≃ Fin k × LieIdx N) (w : Fin k → LieIdx N → ℝ)
    (t : Fin k → ℝ) (j : Fin m) : bigL eqv w t j = w (eqv j).1 (eqv j).2 * t (eqv j).1 := by
  simp [bigL]

private theorem bigG_bigL (F : Field R (Lie N) → ℝ) (A : Field R (Lie N)) {k m : ℕ} (es : Fin k → Link R)
    (eqv : Fin m ≃ Fin k × LieIdx N) (w : Fin k → LieIdx N → ℝ) (t : Fin k → ℝ) :
    bigG F A es eqv (bigL eqv w t) = F (A + ∑ r, t r • atLink (es r) (∑ α, w r α • lieBasis N α)) := by
  simp only [bigG, bigL_apply]
  rw [← slice_sum_eq, ← eqv.sum_comp (fun p => (w p.1 p.2 * t p.1) • atLink (es p.1) (lieBasis N p.2))]

private theorem bigL_single {k m : ℕ} (eqv : Fin m ≃ Fin k × LieIdx N) (w : Fin k → LieIdx N → ℝ) (r : Fin k) :
    bigL eqv w (Pi.single r 1) = ∑ β, w r β • (Pi.single (eqv.symm (r, β)) 1 : Fin m → ℝ) := by
  funext j
  simp only [bigL_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (eqv j).2]
  · by_cases hr : (eqv j).1 = r
    · have : eqv.symm (r, (eqv j).2) = j := by rw [← hr]; simp
      rw [this, hr]
      simp
    · have : eqv.symm (r, (eqv j).2) ≠ j := by
        intro h
        apply hr
        rw [← h]
        simp
      rw [Pi.single_eq_of_ne (Ne.symm this), Pi.single_eq_of_ne hr]
      simp
  · intro β _ hβ
    have : eqv.symm (r, β) ≠ j := by
      intro h
      apply hβ
      rw [← h]
      simp
    rw [Pi.single_eq_of_ne (Ne.symm this)]
    simp
  · simp

/-- **`dirDeriv` is multilinear in the directions**: the expansion in the orthonormal basis. -/
theorem dirDeriv_expand {F : Field R (Lie N) → ℝ} {A : Field R (Lie N)} {k : ℕ} (hF : SmoothSlicesAt k F A)
    (es : Fin k → Link R) (Ys : Fin k → Lie N) :
    dirDeriv F A es Ys = ∑ α : Fin k → LieIdx N,
      (∏ r, inner ℝ (lieBasis N (α r)) (Ys r)) * dirDeriv F A es (fun r => lieBasis N (α r)) := by
  classical
  let eqv : Fin (Fintype.card (Fin k × LieIdx N)) ≃ Fin k × LieIdx N := (Fintype.equivFin _).symm
  have hg : ContDiffAt ℝ k (bigG F A es eqv) 0 := hF _ (fun j => es (eqv j).1) (fun j => lieBasis N (eqv j).2)
  have hg' : ∀ w, ContDiffAt ℝ k (bigG F A es eqv) (bigL eqv w 0) := fun w => by rw [map_zero]; exact hg
  have hY : (fun t : Fin k → ℝ => F (A + ∑ i, t i • atLink (es i) (Ys i))) =
      bigG F A es eqv ∘ bigL eqv (fun r α => inner ℝ (lieBasis N α) (Ys r)) := by
    funext t
    rw [Function.comp_apply, bigG_bigL]
    simp_rw [(lieBasis N).sum_repr']
  have hα : ∀ α : Fin k → LieIdx N, (fun t : Fin k → ℝ => F (A + ∑ i, t i • atLink (es i) (lieBasis N (α i)))) =
      bigG F A es eqv ∘ bigL eqv (fun r β => if β = α r then 1 else 0) := by
    intro α
    funext t
    rw [Function.comp_apply, bigG_bigL]
    simp_rw [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold dirDeriv
  rw [hY, iteratedFDeriv_comp_right_at _ (hg' _)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, bigL_single, map_zero]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, hα, iteratedFDeriv_comp_right_at _ (hg' _)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, bigL_single, map_zero, smul_eq_mul]
  congr 1
  congr 1
  funext r
  rw [Finset.sum_eq_single (α r)]
  · simp
  · intro β _ hβ
    simp [hβ]
  · simp

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.Near`
section

open scoped ENNReal Topology Matrix.Norms.Frobenius
open Filter

namespace YMFlow.Lib.Critical

variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

/-- The component at `e` of the slice `t ↦ Σ_r t_r (Y_r at e_r)`, a linear map. -/
def slE {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N) (e : Link R) : (Fin k → ℝ) →L[ℝ] Lie N :=
  ∑ r, (ContinuousLinearMap.proj r).smulRight (atLink (es r) (Ys r) e)

omit [CommRing R] in
theorem slE_apply {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N) (e : Link R) (t : Fin k → ℝ) :
    slE es Ys e t = (∑ r, t r • atLink (es r) (Ys r)) e := by
  simp [slE, Finset.sum_apply]

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.Clause9`
section

open scoped ENNReal Classical

namespace YMFlow.Lib.Critical

variable {N : ℕ} {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

/-- The derivative of a finite sum of functions which are `C^k` along the slice. -/
theorem dirDeriv_finset_sum {ι : Type} (S : Finset ι) {F : ι → Field ℤ (Lie N) → ℝ} {k : ℕ} (A : Field ℤ (Lie N))
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N)
    (h : ∀ i ∈ S, ContDiffAt ℝ k (fun t : Fin k → ℝ => F i (A + ∑ r, t r • atLink (es r) (Ys r))) 0) :
    dirDeriv (fun B => ∑ i ∈ S, F i B) A es Ys = ∑ i ∈ S, dirDeriv (F i) A es Ys := by
  unfold dirDeriv
  rw [iteratedFDeriv_fun_sum_apply h, sum_apply]

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.Leib`
section

open scoped ENNReal

namespace YMFlow.Lib.Critical

variable {N : ℕ}

/-- Lists of directions. -/
abbrev DL (N : ℕ) : Type := List (Link ℤ × Lie N)

theorem dD_eq_dirDeriv (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) (l : DL N) :
    YMFlow.Lib.Taylor.dD F B l = dirDeriv F B (fun r : Fin l.length => l[r.1].1) (fun r => l[r.1].2) := by
  have h := YMFlow.Lib.Taylor.dD_ofFn_dirDeriv F B (fun r : Fin l.length => l[r.1].1) (fun r => l[r.1].2)
  have e : (List.ofFn fun r : Fin l.length => (l[r.1].1, l[r.1].2)) = l := List.ofFn_getElem
  rw [e] at h
  exact h

theorem prod_map_le {α : Type} (l : List α) {f g : α → ℝ} (h0 : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) :
    (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul (h a) ih (List.prod_nonneg fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact h0 y) ((h0 a).trans (h a))

theorem prod_map_nonneg {α : Type} (l : List α) {f : α → ℝ} (h0 : ∀ x, 0 ≤ f x) : 0 ≤ (l.map f).prod :=
  List.prod_nonneg fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact h0 y

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.DecayN`
section

open scoped ENNReal Classical

namespace YMFlow.Lib.Critical

variable {N : ℕ} {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

/-- The weight of a direction seen from a point. -/
def wt (a : ℝ) (y : Pt ℤ) (x : Link ℤ × Lie N) : ℝ := Real.exp (-(a * (pdist y x.1.1 : ℝ))) * ‖x.2‖

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.DecayP`
section

open scoped ENNReal Classical

namespace YMFlow.Lib.Critical

variable {N : ℕ} {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

theorem slE_single {k : ℕ} (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) (e : Link ℤ) (r : Fin k) :
    slE es Ys e (Pi.single r 1) = if es r = e then Ys r else 0 := by
  rw [slE_apply, Finset.sum_apply, Finset.sum_eq_single r]
  · by_cases h : es r = e
    · simp [atLink, h]
    · simp [atLink, h, Ne.symm h]
  · intro r' _ hr'; simp [hr']
  · simp

/-- A derivative of a function of one link. -/
theorem dirDeriv_link {F : Lie N → ℝ} {k : ℕ} (hF : ContDiffAt ℝ k F 0) (e : Link ℤ) (es : Fin k → Link ℤ)
    (Ys : Fin k → Lie N) :
    dirDeriv (fun B => F (B e)) 0 es Ys = iteratedFDeriv ℝ k F 0 (fun r => if es r = e then Ys r else 0) := by
  have e1 : (fun t : Fin k → ℝ => (fun B : Field ℤ (Lie N) => F (B e)) (0 + ∑ r, t r • atLink (es r) (Ys r))) =
      F ∘ slE es Ys e := by
    funext t; simp only [Function.comp_apply, slE_apply, zero_add]
  have hF' : ContDiffAt ℝ k F (slE es Ys e 0) := by rw [map_zero]; exact hF
  unfold dirDeriv
  rw [e1, iteratedFDeriv_comp_right_at (slE es Ys e) hF', map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext r
  exact slE_single es Ys e r

theorem abs_dirDeriv_link_le {F : Lie N → ℝ} {k : ℕ} (hF : ContDiffAt ℝ k F 0) (e : Link ℤ) (es : Fin k → Link ℤ)
    (Ys : Fin k → Lie N) :
    |dirDeriv (fun B => F (B e)) 0 es Ys| ≤ ‖iteratedFDeriv ℝ k F 0‖ * ∏ r, (if es r = e then ‖Ys r‖ else 0) := by
  rw [dirDeriv_link hF, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  split_ifs <;> simp

/-- The weight of a direction at the link `e`. -/
def wlink (e : Link ℤ) (x : Link ℤ × Lie N) : ℝ := if x.1 = e then ‖x.2‖ else 0

theorem wlink_nonneg (e : Link ℤ) (x : Link ℤ × Lie N) : 0 ≤ wlink e x := by
  unfold wlink; split_ifs <;> simp

theorem wlink_le_wt (a : ℝ) (e : Link ℤ) (x : Link ℤ × Lie N) : wlink e x ≤ wt a e.1 x := by
  unfold wlink wt
  split_ifs with h
  · rw [h, YMFlow.Lib.LatticeSym.pdist_self']; simp
  · positivity

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.InsPi`
section

open scoped ENNReal Classical

namespace YMFlow.Lib.Critical

variable {N : ℕ}

/-- The sum over tuples of a product. -/
theorem hasSum_tuple_prod {α : Type} {g : α → ℝ} (hg : Summable g) (hg0 : ∀ a, 0 ≤ g a) :
    ∀ n : ℕ, HasSum (fun x : Fin n → α => ∏ i, g (x i)) ((∑' a, g a) ^ n)
  | 0 => by simp
  | n + 1 => by
    have ih := hasSum_tuple_prod hg hg0 n
    have hs : Summable fun p : α × (Fin n → α) => g p.1 * ∏ i, g (p.2 i) :=
      Summable.mul_of_nonneg (f := g) (g := fun x : Fin n → α => ∏ i, g (x i)) hg ih.summable hg0
        fun x => Finset.prod_nonneg fun i _ => hg0 (x i)
    have h := HasSum.mul (f := g) (g := fun x : Fin n → α => ∏ i, g (x i)) hg.hasSum ih hs
    rw [pow_succ']
    have e := (Fin.consEquiv fun _ : Fin (n + 1) => α).hasSum_iff (f := fun x => ∏ i, g (x i))
      (a := (∑' a, g a) * (∑' a, g a) ^ n)
    refine e.1 ?_
    have hfun : (fun x : Fin (n + 1) → α => ∏ i, g (x i)) ∘ (Fin.consEquiv fun _ : Fin (n + 1) => α) =
        fun p : α × (Fin n → α) => g p.1 * ∏ i, g (p.2 i) := by
      funext p
      simp [Fin.consEquiv, Fin.prod_univ_succ]
    rw [hfun]
    exact h

variable {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

variable (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b)) (hG : IsGaugeCondOn coarse tg δ c C G)
  (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ0 : 0 < δ)

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.Loc`
section

open scoped ENNReal Classical Topology
open Filter

namespace YMFlow.Lib.Critical

variable {N : ℕ} {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

/-- Localised derivatives at the flat field up to the order `n`, centred at `y`. -/
def LocB (F : Field ℤ (Lie N) → ℝ) (y : Pt ℤ) (n : ℕ) : Prop :=
  SmoothSlicesAt n F 0 ∧ ∃ K a : ℝ, 0 ≤ K ∧ 0 < a ∧ ∀ l : DL N, l.length ≤ n →
    |YMFlow.Lib.Taylor.dD F 0 l| ≤ K * (l.map (wt a y)).prod

/-! ## The kernels -/

/-- A function of one link, smooth at `0`. -/
theorem locB_link {H : Lie N → ℝ} {n : ℕ} (hH : ContDiffAt ℝ n H 0) (e : Link ℤ) :
    LocB (fun B => H (B e)) e.1 n := by
  refine ⟨fun k es Ys => ?_, ∑ m ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ m H 0‖, 1, by positivity, one_pos,
    fun l hl => ?_⟩
  · have e1 : (fun t : Fin k → ℝ => (fun B : Field ℤ (Lie N) => H (B e)) (0 + ∑ r, t r • atLink (es r) (Ys r))) =
        H ∘ slE es Ys e := by
      funext t; simp only [Function.comp_apply, slE_apply, zero_add]
    rw [e1]
    exact ContDiffAt.comp (0 : Fin k → ℝ) (by rw [map_zero]; exact hH) (slE es Ys e).contDiff.contDiffAt
  · rw [dD_eq_dirDeriv]
    refine (abs_dirDeriv_link_le (hH.of_le (by exact_mod_cast hl)) e _ _).trans ?_
    have hP : ∏ r : Fin l.length, (if l[r.1].1 = e then ‖l[r.1].2‖ else 0) = (l.map (wlink e)).prod := by
      rw [← Fin.prod_univ_fun_getElem l (wlink e)]; rfl
    rw [hP]
    refine mul_le_mul (Finset.single_le_sum (f := fun m => ‖iteratedFDeriv ℝ m H 0‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hl))) (prod_map_le _ (wlink_nonneg _) (wlink_le_wt 1 e))
      (prod_map_nonneg _ (wlink_nonneg _)) (by positivity)

variable (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b)) (hG : IsGaugeCondOn coarse tg δ c C G)
  (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ0 : 0 < δ)

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.ClauseAll`
section

open scoped ENNReal Classical Topology
open Filter

namespace YMFlow.Lib.Critical

variable {N : ℕ}

/-! ## The vertex of `-log 𝔥` -/

/-- The vertex of `-log 𝔥` as a finite sum. -/
theorem dirDeriv_negLogHaar (H : HaarChart N) {d : ℕ} (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) :
    dirDeriv (negLogHaarZ H) 0 es Ys =
      ∑ e ∈ Finset.univ.image es, dirDeriv (fun B : Field ℤ (Lie N) => logUpsilonNeg H (B e)) 0 es Ys := by
  have hs : ContDiffAt ℝ d (logUpsilonNeg H) 0 := YMFlow.Lib.Ward.contDiffAt_logUps H d
  rw [← dirDeriv_finset_sum (Finset.univ.image es) (F := fun e (B : Field ℤ (Lie N)) => logUpsilonNeg H (B e)) 0 es Ys
    fun e _ => (locB_link hs e).1 d es Ys]
  unfold dirDeriv
  congr 2
  funext t
  unfold negLogHaarZ
  refine tsum_eq_sum fun e he => ?_
  have h0 : (0 + ∑ r, t r • atLink (es r) (Ys r) : Field ℤ (Lie N)) e = 0 := by
    rw [zero_add, Finset.sum_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    have : e ≠ es r := fun h => he (Finset.mem_image.2 ⟨r, Finset.mem_univ _, h.symm⟩)
    simp [atLink, this]
  rw [h0, YMFlow.Lib.Ward.logUpsilonNeg_zero]

/-! ## The vertices -/

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.Sites`
section

open Filter Topology

namespace YMFlow.Lib.Critical

section Kernels

variable {L : ℕ → ℕ+} {I I' I'' : Type} {J J' J'' : ℕ → Type}

/-- The weights under the passage through an intermediate label. -/
theorem wE_mul {a θ M M' x y d d' D : ℝ} (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hM' : 0 ≤ M') (h : (M + M' + 1) * θ ≤ a) (hy : y ≤ x + d)
    (hd' : 0 ≤ d') (hD : D ≤ d + d') :
    YMFlow.Lib.Critical.wE a θ M x d * YMFlow.Lib.Critical.wE a θ M' y d' ≤ YMFlow.Lib.Critical.wE a θ (M + M' + 1) x D * Real.exp (-(θ * y)) := by
  unfold YMFlow.Lib.Critical.wE
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 : M' * θ * (y + d') ≤ M' * θ * (x + d + d') := by gcongr
  have h2 : (a - (M + M' + 1) * θ) * D ≤ (a - (M + M' + 1) * θ) * (d + d') :=
    mul_le_mul_of_nonneg_left hD (by linarith)
  have h3 : θ * y ≤ θ * (x + d) := by gcongr
  have h4 : 0 ≤ θ * d' := mul_nonneg hθ hd'
  have h5 : 0 ≤ M * θ * d' := mul_nonneg (mul_nonneg hM hθ) hd'
  linarith

variable {S : YMFlow.Lib.Critical.Sys L I J} {S' : YMFlow.Lib.Critical.Sys L I' J'} {S'' : YMFlow.Lib.Critical.Sys L I'' J''} {a θ M M' : ℝ}

/-- The terms of the product of two kernels. -/
theorem cv_term_le {A B C : Type} {t : ℕ → A → B → ℝ} {t' : ℕ → B → C → ℝ} {n : ℕ} (hn : n ≤ 2) {i : A} {j : B}
    {k : C} {D D' w w' W : ℝ} (hD : 0 ≤ D) (hD' : 0 ≤ D') (hw : 0 ≤ w)
    (h : ∀ n ≤ 2, |t n i j| ≤ D * w) (h' : ∀ n ≤ 2, |t' n j k| ≤ D' * w') (hW : w * w' ≤ W) :
    |∑ p ∈ Finset.antidiagonal n, t p.1 i j * t' p.2 j k| ≤ 3 * (D * D') * W := by
  have hb : ∀ p ∈ Finset.antidiagonal n, |t p.1 i j * t' p.2 j k| ≤ D * D' * W := by
    intro p hp
    have hp' := Finset.mem_antidiagonal.1 hp
    rw [abs_mul]
    calc |t p.1 i j| * |t' p.2 j k| ≤ (D * w) * (D' * w') :=
          mul_le_mul (h _ (by omega)) (h' _ (by omega)) (abs_nonneg _) (mul_nonneg hD hw)
      _ = D * D' * (w * w') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW (mul_nonneg hD hD')
  have h0 : 0 ≤ D * D' * W := (abs_nonneg _).trans (hb (0, n) (by simp))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hb).trans ?_)
  rw [Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  have : ((n + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : n + 1 ≤ 3)
  nlinarith

/-- **The limit of the product of two families of kernels.** -/
theorem Cvg.cv {t : ∀ m, ℕ → J m → J' m → ℝ} {t' : ∀ m, ℕ → J' m → J'' m → ℝ} {u : ℕ → I → I' → ℝ}
    {u' : ℕ → I' → I'' → ℝ} (h : YMFlow.Lib.Critical.Dec S S' a θ M t) (h' : YMFlow.Lib.Critical.Dec S' S'' a θ M' t') (c : YMFlow.Lib.Critical.Cvg S S' t u)
    (c' : YMFlow.Lib.Critical.Cvg S' S'' t' u') (hθ : 0 < θ) (hM : 0 ≤ M) (hM' : 0 ≤ M') (ha : (M + M' + 1) * θ ≤ a) :
    YMFlow.Lib.Critical.Cvg S S'' (fun m => YMFlow.Lib.Critical.cv (t m) (t' m)) (YMFlow.Lib.Critical.cv u u') := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨D', hD', h'⟩ := h'
  intro n hn i k
  unfold YMFlow.Lib.Critical.cv
  set x' : ℝ := ((pdist (S.pos i) 0 : ℕ) : ℝ)
  refine S'.toLft.tannery (w := fun j => (3 * (D * D') * Real.exp ((M + M' + 1) * θ * x')) *
    Real.exp (-(θ * (pdist (S'.pos j) 0 : ℝ)))) ((S'.sm θ hθ).mul_left _) (fun _ => by positivity) ?_ ?_
  · filter_upwards [h, h'] with m hm hm' j
    rw [S'.nT_lf]
    set x := S.nT m (S.pr m i)
    have hW := wE_mul (a := a) (M := M) (D := 0) hθ.le hM hM' ha (YMFlow.Lib.Critical.nT_le_add S S' m (S.pr m i) j)
      (YMFlow.Lib.Critical.dT_nonneg S' S'' m j (S''.pr m k)) (add_nonneg (YMFlow.Lib.Critical.dT_nonneg _ _ _ _ _) (YMFlow.Lib.Critical.dT_nonneg _ _ _ _ _))
    have hx : YMFlow.Lib.Critical.wE a θ (M + M' + 1) x 0 ≤ Real.exp ((M + M' + 1) * θ * x') := by
      unfold YMFlow.Lib.Critical.wE
      have : (M + M' + 1) * θ * x ≤ (M + M' + 1) * θ * x' := by gcongr; exact S.nT_pr_le m i
      exact Real.exp_le_exp.2 (by linarith)
    refine (cv_term_le hn hD hD' (YMFlow.Lib.Critical.wE_pos _ _ _ _ _).le (fun n hn => hm n hn (S.pr m i) j)
      (fun n hn => hm' n hn j (S''.pr m k)) (hW.trans (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le))).trans
      (le_of_eq (by ring))
  · intro j
    refine tendsto_finsetSum _ fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.1 hp
    exact (c _ (by omega) i j).mul (c' _ (by omega) j k)

end Kernels

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.InsT`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical

variable {N : ℕ}

/-- The insertion of `su` into the Taylor series of `F`. -/
def jZ (F : Field ℤ (Lie N) → ℝ) (u : FLab N → ℝ) (n : ℕ) : ℝ := YMFlow.Lib.Critical.insJ (YMFlow.Lib.Critical.cfT F) (YMFlow.Lib.Critical.lnJ u) n

theorem jZ_zero (F : Field ℤ (Lie N) → ℝ) (u : FLab N → ℝ) : jZ F u 0 = YMFlow.Lib.Critical.cfT F 0 ![] := rfl

theorem jZ_one (F : Field ℤ (Lie N) → ℝ) (u : FLab N → ℝ) : jZ F u 1 = ∑' ℓ, YMFlow.Lib.Critical.cfT F 1 ![ℓ] * u ℓ := by
  simp [jZ, YMFlow.Lib.Critical.insJ, YMFlow.Lib.Critical.lnJ]

theorem jZ_two (F : Field ℤ (Lie N) → ℝ) (u : FLab N → ℝ) :
    jZ F u 2 = (∑' p : FLab N × FLab N, YMFlow.Lib.Critical.cfT F 2 ![p.1, p.2] * (u p.1 * u p.2)) / 2 := by
  simp [jZ, YMFlow.Lib.Critical.insJ, YMFlow.Lib.Critical.lnJ]

/-! ## Lists -/

/-! ## Functions which admit the insertion -/

variable {F G : Field ℤ (Lie N) → ℝ} {u : FLab N → ℝ}

/-! ## Sums -/

/-! ## Localised derivatives -/

/-- Localised derivatives on the labels. -/
def JB (F : Field ℤ (Lie N) → ℝ) (y : Pt ℤ) : Prop :=
  SmoothSlicesAt 2 F 0 ∧ ∃ K a : ℝ, 0 ≤ K ∧ 0 < a ∧ ∀ n ≤ 2, ∀ ℓ : Fin n → FLab N,
    |YMFlow.Lib.Critical.cfT F n ℓ| ≤ K * ∏ r, Real.exp (-(a * (pdist y (ℓ r).1.1 : ℝ)))

/-- Linear growth. -/
def LG (u : FLab N → ℝ) : Prop := ∃ D : ℝ, 0 ≤ D ∧ ∀ ℓ, |u ℓ| ≤ D * (1 + (pdist ℓ.1.1 0 : ℝ))

theorem LG.summable (hu : LG u) {a : ℝ} (ha : 0 < a) (y : Pt ℤ) :
    Summable fun ℓ : FLab N => Real.exp (-(a * (pdist y ℓ.1.1 : ℝ))) * |u ℓ| := by
  obtain ⟨D, hD, hu⟩ := hu
  have h := (hasSum_lab (N := N) (fun x => by positivity) (YMFlow.Lib.Series.summable_row ha 1 y)).summable
  refine (h.mul_left (D * (1 + (pdist y 0 : ℝ)))).of_nonneg_of_le (fun _ => by positivity) fun ℓ => ?_
  have ht : (pdist ℓ.1.1 0 : ℝ) ≤ pdist y ℓ.1.1 + pdist y 0 := by
    have h := YMFlow.Lib.LatticeSym.pdist_triangle ℓ.1.1 y 0
    rw [YMFlow.Lib.LatticeSym.pdist_comm' ℓ.1.1 y] at h
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ pdist y 0 := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ pdist y ℓ.1.1 := Nat.cast_nonneg _
  have h2 : |u ℓ| ≤ D * (1 + (pdist y 0 : ℝ)) * (1 + pdist y ℓ.1.1) := by
    refine (hu ℓ).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hD
  have hE := Real.exp_pos (-(a * (pdist y ℓ.1.1 : ℝ)))
  rw [pow_one]
  calc _ ≤ Real.exp (-(a * (pdist y ℓ.1.1 : ℝ))) * (D * (1 + (pdist y 0 : ℝ)) * (1 + pdist y ℓ.1.1)) :=
        mul_le_mul_of_nonneg_left h2 hE.le
    _ = _ := by ring

/-- The sums over tuples of labels. -/
theorem JB.summable {y : Pt ℤ} (h : JB F y) (hu : LG u) {n : ℕ} (hn : n ≤ 2) :
    Summable fun ℓ : Fin n → FLab N => YMFlow.Lib.Critical.cfT F n ℓ * ∏ r, u (ℓ r) := by
  obtain ⟨-, K, a, hK, ha, hb⟩ := h
  have h1 := (hasSum_tuple_prod (hu.summable ha y) (fun _ => by positivity) n).summable.mul_left K
  refine Summable.of_norm_bounded h1 fun ℓ => ?_
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, Finset.prod_mul_distrib, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb n hn ℓ) (Finset.prod_nonneg fun _ _ => abs_nonneg _)

/-- The insertion of the definitions on the labels. -/
theorem tsum_expand (hF : SmoothSlicesAt 2 F 0) (A : Field ℤ (Lie N)) {n : ℕ} (hn : n ≤ 2)
    (hs : Summable fun ℓ : Fin n → FLab N => YMFlow.Lib.Critical.cfT F n ℓ * ∏ r, YMFlow.Lib.Critical.crd A (ℓ r)) :
    ∑' es : Fin n → Link ℤ, dirDeriv F 0 es (fun r => A (es r)) =
      ∑' ℓ : Fin n → FLab N, YMFlow.Lib.Critical.cfT F n ℓ * ∏ r, YMFlow.Lib.Critical.crd A (ℓ r) := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Link ℤ) (fun _ => LieIdx N)).symm.tsum_eq
    fun ℓ : Fin n → FLab N => YMFlow.Lib.Critical.cfT F n ℓ * ∏ r, YMFlow.Lib.Critical.crd A (ℓ r)]
  have hs' := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Link ℤ) (fun _ => LieIdx N)).symm.summable_iff.2 hs
  refine Eq.trans ?_ (Summable.tsum_prod hs').symm
  refine tsum_congr fun es => ?_
  rw [dirDeriv_expand (fun k es Ys => (hF k es Ys).of_le (by exact_mod_cast hn)) es, tsum_fintype]
  exact Finset.sum_congr rfl fun α _ => mul_comm _ _

/-- **The insertion of the definitions is `jZ`.** -/
theorem tIns_eq {y : Pt ℤ} (h : JB F y) (A : Field ℤ (Lie N)) (hu : LG fun ℓ => YMFlow.Lib.Critical.crd A ℓ) {n : ℕ} (hn : n ≤ 2) :
    M2.taylorInsert F A n = jZ F (fun ℓ => YMFlow.Lib.Critical.crd A ℓ) n := by
  unfold M2.taylorInsert
  rw [tsum_expand h.1 A hn (h.summable hu hn)]
  interval_cases n
  · rw [tsum_fintype, jZ_zero]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Finset.sum_singleton,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact congrArg (YMFlow.Lib.Critical.cfT F 0) (Subsingleton.elim _ _)
  · rw [← (Equiv.funUnique (Fin 1) (FLab N)).symm.tsum_eq, jZ_one]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    refine tsum_congr fun ℓ => ?_
    simp only [Finset.univ_unique, Finset.prod_singleton]
    congr 2; funext r; fin_cases r; rfl
  · rw [← (finTwoArrowEquiv (FLab N)).symm.tsum_eq, jZ_two]
    rw [div_eq_inv_mul]
    simp [Fin.prod_univ_two, finTwoArrowEquiv]

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.LineT`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical

variable {N : ℕ} {ε c₀ : ℝ} {Cj : ℕ → ℝ} {T : Type} {TT : ℕ+ → Type}

variable {K : Construction N ε} {W0 : LocalAction N c₀ Cj} {r r' : ℝ} {Lc : ℕ → ℕ+}
  {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ}

/-- The smallness of the rate `a` and of the growth `θ`. -/
structure Rates (K : Construction N ε) (c : ℝ) (c₁ : ℕ → ℝ) (a θ : ℝ) : Prop where
  θ0 : 0 < θ
  aθ : 1000 * θ ≤ a
  ac : 3 * a ≤ c
  ac₁ : ∀ n ≤ 2, a * K.b + 2 * a ≤ c₁ n

theorem Rates.le {a θ : ℝ} (hr : Rates K c c₁ a θ) {x : ℝ} (hx : x ≤ 1000) : x * θ ≤ a :=
  (mul_le_mul_of_nonneg_right hx hr.θ0.le).trans hr.aθ

theorem Rates.a0 {a θ : ℝ} (hr : Rates K c c₁ a θ) : 0 < a := by have := hr.θ0; have := hr.aθ; linarith

theorem Rates.ac₁' {a θ : ℝ} (hr : Rates K c c₁ a θ) : ∀ n ≤ 2, 2 * a ≤ c₁ n := fun n hn => by
  have := hr.ac₁ n hn
  have h2 : 0 ≤ a * K.b := mul_nonneg hr.a0.le (Nat.cast_nonneg _)
  linarith

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.Star`
section

open Filter Topology

namespace YMFlow.Lib.Critical

variable {N : ℕ} {L : ℕ → ℕ+}

theorem vpT_nonneg {L : ℕ+} {d : ℕ} (is : Fin d → FLabT L N) : 0 ≤ YMFlow.Lib.Critical.vpT is := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

end YMFlow.Lib.Critical

end

-- from `YMFlow.M3.Proofs.FieldEnergyS.VData`
section

open Filter Topology
open scoped Classical

namespace YMFlow.Lib.Critical

open YMFlow.Lib.Taylor (XB)

variable {N : ℕ} {L : ℕ → ℕ+} {d : ℕ}

/-! ## The vertices of `-log 𝔥` -/

section Haar

/-- The derivatives of a sum of one function over the links. -/
theorem dirDeriv_sum_link {R : Type} [CommRing R] [DecidableEq R] {F : Lie N → ℝ} (hF : ContDiffAt ℝ d F 0) (S : Finset (Link R))
    (es : Fin d → Link R) (Ys : Fin d → Lie N) (hS : ∀ r, es r ∈ S) (r₀ : Fin d) :
    dirDeriv (fun B : Field R (Lie N) => ∑ e ∈ S, F (B e)) 0 es Ys =
      if ∀ r, es r = es r₀ then iteratedFDeriv ℝ d F 0 Ys else 0 := by
  set Λ : Link R → (Fin d → ℝ) →L[ℝ] Lie N := fun e =>
    ∑ r, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) r).smulRight (if es r = e then Ys r else 0)
  have hΛ : ∀ e t, Λ e t = ∑ r, t r • (if es r = e then Ys r else 0) := fun e t => by simp [Λ]
  have h1 : (fun t : Fin d → ℝ => ∑ e ∈ S, F ((0 + ∑ r, t r • atLink (es r) (Ys r) : Field R (Lie N)) e)) =
      fun t => ∑ e ∈ S, F (0 + Λ e t) := by
    funext t
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hΛ, Pi.add_apply, Pi.zero_apply, Finset.sum_apply]
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Pi.smul_apply, atLink, Pi.single_apply]
    by_cases h : e = es r
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg fun h' => h h'.symm]
  have hF' : ∀ e, ContDiffAt ℝ d F (0 + Λ e 0) := fun e => by rw [map_zero, add_zero]; exact hF
  have h2 : ∀ e ∈ S, ContDiffAt ℝ d (fun t => F (0 + Λ e t)) 0 := fun e _ =>
    ContDiffAt.comp (g := F) (0 : Fin d → ℝ) (hF' e) (contDiffAt_const.add (Λ e).contDiff.contDiffAt)
  have h3 : ∀ e, iteratedFDeriv ℝ d (fun t => F (0 + Λ e t)) 0 (fun i => Pi.single i 1) =
      iteratedFDeriv ℝ d F 0 fun r => if es r = e then Ys r else 0 := fun e => by
    rw [YMFlow.Lib.Taylor.iteratedFDeriv_comp_affine (Λ e) (hF' e), map_zero, add_zero,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext r
    rw [hΛ, Finset.sum_eq_single r (fun r' _ h' => by simp [h']) (by simp)]
    simp
  unfold dirDeriv
  rw [h1, iteratedFDeriv_fun_sum_apply h2, _root_.sum_apply]
  simp only [h3]
  have h4 : ∀ e, e ≠ es r₀ → iteratedFDeriv ℝ d F 0 (fun r => if es r = e then Ys r else 0) = 0 := fun e he =>
    ContinuousMultilinearMap.map_coord_zero _ r₀ (if_neg fun h => he h.symm)
  rw [Finset.sum_eq_single (es r₀) (fun e _ he => h4 e he) fun h => absurd (hS r₀) h]
  split_ifs with h
  · congr 1; funext r; rw [if_pos (h r)]
  · push Not at h
    obtain ⟨r, hr⟩ := h
    exact ContinuousMultilinearMap.map_coord_zero _ r (if_neg hr)

/-- The vertex on `ℤ⁴`. -/
def haarZ (H : HaarChart N) (n : ℕ) (is : Fin d → FLab N) : ℝ :=
  if n = 0 then dirDeriv (negLogHaarZ H) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is) else 0

theorem negLogHaarZ_val (H : HaarChart N) (es : Fin d → Link ℤ) (Ys : Fin d → Lie N) (r₀ : Fin d) :
    dirDeriv (negLogHaarZ H) 0 es Ys = if ∀ r, es r = es r₀ then iteratedFDeriv ℝ d (logUpsilonNeg H) 0 Ys else 0 := by
  have hs : ContDiffAt ℝ d (logUpsilonNeg H) 0 := YMFlow.Lib.Ward.contDiffAt_logUps H d
  rw [dirDeriv_negLogHaar, ← dirDeriv_finset_sum (Finset.univ.image es)
    (F := fun e (B : Field ℤ (Lie N)) => logUpsilonNeg H (B e)) 0 es Ys fun e _ => (locB_link hs e).1 d es Ys]
  exact dirDeriv_sum_link hs (Finset.univ.image es) es Ys (fun r => Finset.mem_image_of_mem _ (Finset.mem_univ r)) r₀

/-- **The vertices of `-log 𝔥`.** -/
theorem logh_good (H : HaarChart N) {hL : Tendsto (fun m => (L m : ℕ)) atTop atTop} (hd : 0 < d) {μ κ : ℝ}
    (hμ : 0 ≤ μ) : YMFlow.Lib.Critical.VGood hL μ κ (fun m (_ : ℝ) (is : Fin d → FLabT (L m) N) =>
      dirDeriv (fun A : Field (Torus (L m)) (Lie N) => ∑ e, logUpsilonNeg H (A e)) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is)) (haarZ H) := by
  have hs : ContDiffAt ℝ d (logUpsilonNeg H) 0 := YMFlow.Lib.Ward.contDiffAt_logUps H d
  set r₀ : Fin d := ⟨0, hd⟩
  set B := ‖iteratedFDeriv ℝ d (logUpsilonNeg H) 0‖
  have hv : ∀ m (is : Fin d → FLabT (L m) N),
      dirDeriv (fun A : Field (Torus (L m)) (Lie N) => ∑ e, logUpsilonNeg H (A e)) 0 (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is) =
        if ∀ r, YMFlow.Lib.Critical.lk is r = YMFlow.Lib.Critical.lk is r₀ then iteratedFDeriv ℝ d (logUpsilonNeg H) 0 (YMFlow.Lib.Critical.bs is) else 0 := fun m is =>
    dirDeriv_sum_link hs Finset.univ (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is) (fun r => Finset.mem_univ _) r₀
  refine ⟨Eventually.of_forall fun m is => contDiffAt_const, fun n hn => ⟨B, norm_nonneg _, Eventually.of_forall fun m is => ?_⟩,
    fun n hn is => ?_⟩
  · beta_reduce
    rw [YMFlow.Lib.Misc.tc_const, hv]
    have hpos : 0 ≤ B * Real.exp (μ * YMFlow.Lib.Critical.vpT is) * Real.exp (-(κ * YMFlow.Lib.Critical.vlT is)) := by positivity
    by_cases hn0 : n = 0
    swap
    · rw [if_neg hn0, abs_zero]; exact hpos
    rw [if_pos hn0]
    split_ifs with h
    swap
    · rw [abs_zero]; exact hpos
    have h1 : YMFlow.Lib.Critical.vlT is = 0 := Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun r' _ => by
      have h2 : (is r).1 = (is r').1 := (h r).trans (h r').symm
      rw [h2, YMFlow.Lib.Poly.pdist_self', Nat.cast_zero]
    rw [h1, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have h2 := (iteratedFDeriv ℝ d (logUpsilonNeg H) 0).le_opNorm (YMFlow.Lib.Critical.bs is)
    have h3 : ∏ r, ‖YMFlow.Lib.Critical.bs is r‖ = 1 := Finset.prod_eq_one fun r _ => YMFlow.Lib.Critical.norm_bs is r
    rw [h3, mul_one, Real.norm_eq_abs] at h2
    exact h2.trans (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hμ (vpT_nonneg is))))
  · refine tendsto_const_nhds.congr' ?_
    have h1 : ∀ᶠ m in atTop, ∀ r, (projLink (L m) (is r).1 = projLink (L m) (is r₀).1 ↔ (is r).1 = (is r₀).1) :=
      eventually_all.2 fun r => YMFlow.Lib.Critical.projLink_eq_ev hL _ _
    filter_upwards [h1] with m hm
    rw [YMFlow.Lib.Misc.tc_const, hv]
    unfold haarZ
    rw [negLogHaarZ_val H (YMFlow.Lib.Critical.lk is) (YMFlow.Lib.Critical.bs is) r₀]
    have h2 : (∀ r, YMFlow.Lib.Critical.lk (fun r => (YMFlow.Lib.Critical.fSys N hL).pr m (is r)) r = YMFlow.Lib.Critical.lk (fun r => (YMFlow.Lib.Critical.fSys N hL).pr m (is r)) r₀) ↔
        ∀ r, YMFlow.Lib.Critical.lk is r = YMFlow.Lib.Critical.lk is r₀ := forall_congr' hm
    simp only [h2]
    rfl

end Haar

end YMFlow.Lib.Critical

end

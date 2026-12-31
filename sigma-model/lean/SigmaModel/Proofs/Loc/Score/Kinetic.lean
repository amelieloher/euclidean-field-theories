module

public import SigmaModel.Proofs.Loc.Score.Contraction
public import SigmaModel.Proofs.Obs.Fold.FreeKernelFold
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Transfer of the kinetic energy in `LocChordScore` to the rectangle, L3050–L3053. -/

public section

namespace SigmaModel.LocScore

open scoped Matrix

private theorem sum_cover {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (p : G →+ H) (hp : Function.Surjective p) (f : H → ℝ) :
    letI : Fintype p.ker := Fintype.ofFinite _
    (∑ g, f (p g)) = (Fintype.card p.ker : ℝ) * ∑ h, f h := by
  classical
  let : Fintype p.ker := Fintype.ofFinite _
  let s (h : H) := (hp h).choose
  have hs (h : H) : p (s h) = h := (hp h).choose_spec
  let e : H × p.ker ≃ G :=
    { toFun x := s x.1 + x.2.val
      invFun g := (p g, ⟨g - s (p g), by simp [hs]⟩)
      left_inv x := by
        have hx : p x.2.val = 0 := x.2.property
        have he : p (s x.1 + x.2.val) = x.1 := by simp [hs, hx]
        refine Prod.ext he (Subtype.ext ?_)
        simp only [he]
        abel
      right_inv g := by dsimp; abel }
  calc
    (∑ g, f (p g)) = ∑ x : H × p.ker, f (p (e x)) :=
      (Equiv.sum_comp e (fun g => f (p g))).symm
    _ = ∑ x : H × p.ker, f x.1 := by
      apply Finset.sum_congr rfl
      intro x _
      change f (p (s x.1 + x.2.val)) = f x.1
      have hx : p x.2.val = 0 := x.2.property
      simp [hs, hx]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

private theorem fold_action {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (a : Lattice → ℝ) (ha : Summable (fun z => ‖a z‖))
    (f : G → ℝ) (x : G) :
    (∑ y, foldKernel T.lift T.proj (convKer a) x y * f y) =
      ∑' z, a z * f (x + T.proj z) := by
  let A := fun z : Lattice => a (z - T.lift x) * f (T.proj z)
  let e := Equiv.sigmaFiberEquiv T.proj
  have hr : Summable (fun z : Lattice => ‖a (z - T.lift x)‖) :=
    (Equiv.subRight (T.lift x)).summable_iff.mpr ha
  have hA : Summable A := by
    refine (hr.mul_right (∑ y, ‖f y‖)).of_norm_bounded fun z => ?_
    dsimp only [A]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun y _ => norm_nonneg (f y)) (Finset.mem_univ _))
      (norm_nonneg _)
  have hσ := e.summable_iff.mpr hA
  calc
    _ = ∑ y : G, ∑' z : {z : Lattice // T.proj z = y}, A z := by
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold foldKernel convKer
      rw [← tsum_mul_right]
      exact tsum_congr fun z => by
        change a (z.val - T.lift x) * f y = a (z.val - T.lift x) * f (T.proj z.val)
        rw [z.property]
    _ = ∑' z, A z :=
      (tsum_fintype _).symm.trans (hσ.tsum_sigma.symm.trans (e.tsum_eq A))
    _ = ∑' z, a z * f (x + T.proj z) := by
      rw [← (Equiv.addLeft (T.lift x)).tsum_eq A]
      apply tsum_congr
      intro z
      simp [A, map_add, T.proj_lift, add_comm]

private theorem fold_action_cover {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (T : Periods G) (U : Periods H)
    (p : G →+ H) (hp : p.comp T.proj = U.proj) (a : Lattice → ℝ)
    (ha : Summable (fun z => ‖a z‖)) (f : H → ℝ) (x : G) :
    (∑ y, foldKernel T.lift T.proj (convKer a) x y * f (p y)) =
      ∑ y, foldKernel U.lift U.proj (convKer a) (p x) y * f y := by
  change (∑ y, foldKernel T.lift T.proj (convKer a) x y * (f ∘ p) y) = _
  rw [fold_action T a ha (f ∘ p), fold_action U a ha]
  refine tsum_congr fun z => ?_
  have hz : p (T.proj z) = U.proj z := DFunLike.congr_fun hp z
  simp [map_add, hz]

private theorem lattice_plane (z : Lattice) : toLattice (toPlane z) = z := by
  funext j
  fin_cases j <;> rfl

private theorem lattice_add (z w : Site 0 0) :
    toLattice (z + w) = toLattice z + toLattice w := by
  funext j
  fin_cases j <;> rfl

/-- Application of an edge kernel to the periodic differences of a field. -/
noncomputable def periodicEdgeMap {G V : Type} [AddCommGroup G] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Periods G) (S : StepGeometry) (i : ℕ) (f : G → V)
    (x : G) (μ : Fin 2) : V :=
  S.apply i (fun e => f (T.proj (toLattice e.tip)) - f (T.proj (toLattice e.1)))
    (toPlane (T.lift x), μ)

private theorem edge_map_cover {G H V : Type} [AddCommGroup G] [AddCommGroup H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : Periods G) (U : Periods H)
    (S : StepGeometry) (i : ℕ) (p : G →+ H) (hp : p.comp T.proj = U.proj)
    (f : H → V) (x : G) (μ : Fin 2) :
    periodicEdgeMap T S i (f ∘ p) x μ = periodicEdgeMap U S i f (p x) μ := by
  have hz (z : Lattice) : p (T.proj z) = U.proj z := DFunLike.congr_fun hp z
  have hLift : U.proj (T.lift x) = p x := by rw [← hz, T.proj_lift]
  unfold periodicEdgeMap StepGeometry.apply
  apply tsum_congr
  intro y
  apply Finset.sum_congr rfl
  intro ν _
  have hb : U.proj (toLattice (toPlane (T.lift x) + y)) =
      U.proj (toLattice (toPlane (U.lift (p x)) + y)) := by
    simp only [lattice_add, lattice_plane, map_add, U.proj_lift, hLift]
  have ht : U.proj (toLattice (Bond.tip (toPlane (T.lift x) + y, ν))) =
      U.proj (toLattice (Bond.tip (toPlane (U.lift (p x)) + y, ν))) := by
    simp only [Bond.tip, lattice_add, lattice_plane, map_add, hLift, U.proj_lift]
  simp only [Function.comp_apply, hz, hb, ht]

private def rectangularCover (a c m : ℕ) (ha : a ∣ m) (hc : c ∣ m) :
    Site m m →+ Site a c where
  toFun z := (ZMod.castHom ha (ZMod a) z.1, ZMod.castHom hc (ZMod c) z.2)
  map_zero' := by simp
  map_add' x y := Prod.ext (map_add (ZMod.castHom ha (ZMod a)) x.1 y.1)
    (map_add (ZMod.castHom hc (ZMod c)) x.2 y.2)

private theorem rectangularCover_comp (a c m : ℕ) (ha : a ∣ m) (hc : c ∣ m) :
    (rectangularCover a c m ha hc).comp (Periods.square m m).proj =
      (Periods.square a c).proj := by
  apply AddMonoidHom.ext
  intro z
  change (ZMod.castHom ha (ZMod a) (z 0 : ZMod m),
    ZMod.castHom hc (ZMod c) (z 1 : ZMod m)) = ((z 0 : ZMod a), (z 1 : ZMod c))
  simp

noncomputable def kineticAt {G : Type} [AddCommGroup G] (T : Periods G)
    (S : StepGeometry) (i : ℕ) (f : G → ℝ) (x : G) : ℝ :=
  ∑ μ, (S.c₀ * (f (x + T.step μ) - f x) ^ 2 + periodicEdgeMap T S i f x μ ^ 2)

theorem rectangleKinetic {A : ℕ → ℝ} {F : FormClass} (φ : ℝ → ℝ)
    (L : ℕ) [NeZero L] (S : StepGeometry) {C_L : ℝ}
    (hS : S.IsValid φ L C_L) (hg : (ordinaryGrid φ L).IsRegular A)
    (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ) (hκ : ∀ i, IsForm F (κ i))
    (hκ₀ : κ 0 = laplaceForm) (hC : IsFreeTower (fun _ => ordinaryGrid φ L) κ C)
    (i a c : ℕ) [NeZero a] [NeZero c] (ha : 3 ≤ a) (f : Site a c → ℝ) :
    let T := Periods.square a c
    (∑ x, kineticAt T S i f x) =
      ∑ x, f x * ∑ y, foldKernel T.lift T.proj (convKer (κ i)) x y * f y := by
  classical
  intro T
  let m := a * c
  have hm : 3 ≤ m := by
    have hc : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (NeZero.ne c)
    dsimp [m]
    exact ha.trans (by simpa using Nat.mul_le_mul_left a hc)
  let : NeZero m := ⟨by omega⟩
  let U := Periods.square m m
  let p := rectangularCover a c m (dvd_mul_right _ _) (dvd_mul_left _ _)
  have hp : p.comp U.proj = T.proj := rectangularCover_comp a c m _ _
  have hp' (z : Lattice) : p (U.proj z) = T.proj z := DFunLike.congr_fun hp z
  have hsur : Function.Surjective p := fun x => ⟨U.proj (T.lift x), by rw [hp', T.proj_lift]⟩
  let J : Site m m → ℝ := f ∘ p
  have hForm :
      (∑ x, kineticAt U S i J x) =
        ∑ x, J x * ∑ y, foldKernel U.lift U.proj (convKer (κ i)) x y * J y := by
    have h := hS.root i m hm J
    have he : (freeKernel φ L m i : Matrix (Site m m) (Site m m) ℝ) =
        foldKernel U.lift U.proj (convKer (κ i)) :=
      funext fun x => funext fun y => FreeKernelFold.proof φ A F L κ C hg hκ hκ₀ hC i m x y
    rw [he] at h
    rw [Fintype.sum_prod_type] at h
    have hStep (μ : Fin 2) : U.step μ = step m m μ := by
      fin_cases μ <;> simp [U, Periods.step, Periods.square, unitStep, step]
    have hProj (z : Site 0 0) : U.proj (toLattice z) = toTorus m z := rfl
    have hLift (x : Site m m) : toPlane (U.lift x) = liftSite x := by
      apply Prod.ext
      · change (x.1.valMinAbs : ℤ) = x.1.valMinAbs
        rfl
      · change (x.2.valMinAbs : ℤ) = x.2.valMinAbs
        rfl
    simpa only [kineticAt, hStep, periodicEdgeMap, hProj, hLift,
      Bond.tip, Prod.fst, Prod.snd, dotProduct, Matrix.mulVec] using h
  have hKin (x : Site m m) : kineticAt U S i J x = kineticAt T S i f (p x) := by
    unfold kineticAt
    refine Finset.sum_congr rfl fun μ _ => ?_
    have he : p (U.step μ) = T.step μ := hp' _
    simp only [J, Function.comp_apply, map_add, he, edge_map_cover U T S i p hp f]
  have hSum : Summable (fun z => ‖κ i z‖) := by
    have h := ObsFold.conv_abs (hκ i)
    simpa only [convKer, sub_zero] using h.row 0
  have hQuad (x : Site m m) :
      J x * (∑ y, foldKernel U.lift U.proj (convKer (κ i)) x y * J y) =
        f (p x) * ∑ y, foldKernel T.lift T.proj (convKer (κ i)) (p x) y * f y := by
    change f (p x) * (∑ y, foldKernel U.lift U.proj (convKer (κ i)) x y * f (p y)) = _
    rw [fold_action_cover U T p hp (κ i) hSum f x]
  simp_rw [hKin, hQuad] at hForm
  rw [sum_cover p hsur (kineticAt T S i f),
    sum_cover p hsur (fun x => f x * ∑ y, foldKernel T.lift T.proj (convKer (κ i)) x y * f y)]
      at hForm
  have : Nonempty p.ker := ⟨0⟩
  exact mul_left_cancel₀ (by positivity) hForm

private theorem edgeMap_apply_coord {G : Type} [AddCommGroup G] {n : ℕ}
    (T : Periods G) {S : StepGeometry} {φ : ℝ → ℝ} {L : ℕ} [NeZero L] {C : ℝ}
    (hS : S.IsValid φ L C) (i : ℕ) (q : Config G n) (x : G) (μ : Fin 2) (j : Fin n) :
    (periodicEdgeMap T S i (fun a => (q a : Amb n)) x μ) j =
      periodicEdgeMap T S i (fun a => (q a : Amb n) j) x μ := by
  have habs : Summable (fun y : Site 0 0 => ∑ ν, |S.edge i y μ ν|) := by
    apply summable_of_sum_le (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    intro F
    refine (Finset.sum_le_sum fun y _ => ?_).trans (hS.bound i μ F)
    refine Finset.sum_le_sum fun ν _ => le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg (div_nonneg (by norm_num) hS.pos.2.2.le)
        (by unfold siteDist; positivity)))
  let u (y : Site 0 0) (ν : Fin 2) : Amb n :=
    (q (T.proj (toLattice (Bond.tip (toPlane (T.lift x) + y, ν)))) : Amb n) -
      q (T.proj (toLattice (toPlane (T.lift x) + y)))
  have hu (y : Site 0 0) (ν : Fin 2) : ‖u y ν‖ ≤ 2 := by
    have hnorm (a : G) : ‖(q a : Amb n)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using (q a).property
    unfold u
    exact (norm_sub_le _ _).trans (by rw [hnorm, hnorm]; norm_num)
  have hs : Summable (fun y : Site 0 0 => ∑ ν, S.edge i y μ ν • u y ν) := by
    refine (habs.mul_right 2).of_norm_bounded fun y => ?_
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hu y ν) (abs_nonneg _))
  let P : Amb n →L[ℝ] ℝ := PiLp.proj _ _ j
  change P (∑' y, ∑ ν, S.edge i y μ ν • u y ν) = _
  rw [P.map_tsum hs]
  refine tsum_congr fun y => ?_
  simp only [map_sum, map_smul]
  rfl

theorem rectangleKineticVector {A : ℕ → ℝ} {F : FormClass} (φ : ℝ → ℝ)
    (L : ℕ) [NeZero L] (S : StepGeometry) {C_L : ℝ}
    (hS : S.IsValid φ L C_L) (hg : (ordinaryGrid φ L).IsRegular A)
    (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ) (hκ : ∀ i, IsForm F (κ i))
    (hκ₀ : κ 0 = laplaceForm) (hC : IsFreeTower (fun _ => ordinaryGrid φ L) κ C)
    (i a c : ℕ) [NeZero a] [NeZero c] (ha : 3 ≤ a) {n : ℕ}
    (q : Config (Site a c) n) :
    let T := Periods.square a c
    (∑ e : EdgeOf (Site a c), (S.c₀ * ‖T.diff q e‖ ^ 2 +
      ‖S.apply i (bondDiff (T.extend q)) (T.liftBond e)‖ ^ 2)) =
      ∑ x, inner ℝ (q x : Amb n)
        (∑ y, foldKernel T.lift T.proj (convKer (κ i)) x y • (q y : Amb n)) := by
  classical
  intro T
  have hcoord (e : EdgeOf (Site a c)) (j : Fin n) :
      S.apply i (bondDiff (T.extend q)) (T.liftBond e) j =
        periodicEdgeMap T S i (fun a => (q a : Amb n) j) e.1 e.2 :=
    edgeMap_apply_coord T hS i q e.1 e.2 j
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j : Fin n, ∑ x, kineticAt T S i (fun a => (q a : Amb n) j) x := by
      simp only [kineticAt, PiLp.norm_sq_eq_of_L2]
      simp_rw [hcoord, Real.norm_eq_abs, sq_abs, Periods.diff, Periods.tip, PiLp.sub_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = _ := by
      have h (j : Fin n) := rectangleKinetic φ L S hS hg κ C hκ hκ₀ hC i a c ha
        (fun x => (q x : Amb n) j)
      change (∑ j : Fin n, ∑ x, kineticAt T S i (fun x => (q x : Amb n) j) x) = _
      have he : (∑ j : Fin n, ∑ x, kineticAt T S i (fun x => (q x : Amb n) j) x) =
          ∑ j : Fin n, ∑ x, (q x : Amb n) j *
            ∑ y, foldKernel T.lift T.proj (convKer (κ i)) x y * (q y : Amb n) j :=
        Finset.sum_congr rfl fun j _ => h j
      rw [he, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
      congr 1
      let P : Amb n →L[ℝ] ℝ := PiLp.proj _ _ j
      change (∑ y, foldKernel T.lift T.proj (convKer (κ i)) x y * P (q y)) =
        P (∑ y, foldKernel T.lift T.proj (convKer (κ i)) x y • (q y : Amb n))
      simp only [map_sum, map_smul, smul_eq_mul]

theorem foldedForm_properties {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    let K := foldKernel T.lift T.proj (convKer κ)
    (∀ x y, K x y = K y x) ∧ (∀ x, ∑ y, K x y = 0) := by
  intro K
  have hturn (x : Lattice) : quarterTurn (quarterTurn x) = -x := by
    funext i
    fin_cases i <;> simp [quarterTurn]
  have hSymm (x y : Lattice) : convKer κ x y = convKer κ y x := by
    unfold convKer
    rw [← neg_sub y x, ← hturn, hκ.turn, hκ.turn]
  have hper (t : Lattice) (_ : T.proj t = 0) (x y : Lattice) :
      convKer κ (t + x) (t + y) = convKer κ x y := by simp [convKer]
  have hs : Summable (fun z => ‖κ z‖) := by
    simpa only [convKer, sub_zero] using (ObsFold.conv_abs hκ).row 0
  refine ⟨foldedSymmetric T _ hSymm hper, fun x => ?_⟩
  have h := fold_action T κ hs (fun _ => 1) x
  simp only [mul_one, K] at h ⊢
  rw [h]
  have h₀ := hκ.elliptic (fun _ => 0) (fun _ => by simp [Real.pi_nonneg])
  simp only [latticeSymbol, zero_mul, Finset.sum_const_zero, Real.cos_zero,
    mul_one, sub_self, formSymbol, mul_zero] at h₀
  exact le_antisymm h₀.2 h₀.1

theorem foldedForm_weighted {G : Type} [AddCommGroup G] (T : Periods G)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    KernelLe (fun x y => (T.graphDist x y : ℝ)) (F.rate / 2)
      (foldKernel T.lift T.proj (convKer κ)) F.upper F.upper := by
  apply foldedGraphBound T F.rate_pos.le
  · intro t _ x y
    simp [convKer]
  · let f (z : Lattice) := Real.exp (F.rate * euclNorm z) * ‖κ z‖
    have hn (z : Lattice) : 0 ≤ f z := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hb (Z : Finset Lattice) : (∑ z ∈ Z, f z) ≤ F.upper := by
      simpa only [f, Real.norm_eq_abs] using hκ.decay Z
    have hs := summable_of_sum_le hn hb
    have ht := Real.tsum_le_of_sum_le hn hb
    constructor
    · intro x
      let e := Equiv.subRight x
      have h (y : Lattice) : f (e y) =
          Real.exp (F.rate * euclNorm (x - y)) * ‖convKer κ x y‖ := by
        rw [show x - y = -(y - x) from (neg_sub _ _).symm, ObsLoads.euclNorm_neg]
        rfl
      have he := funext h
      refine ⟨?_, (e.tsum_eq f).le.trans ht |> fun hl => ?_⟩
      · exact he ▸ e.summable_iff.mpr hs
      · simpa only [h] using hl
    · intro y
      let e := (Equiv.neg Lattice).trans (Equiv.addLeft y)
      have h (x : Lattice) : f (e x) =
          Real.exp (F.rate * euclNorm (x - y)) * ‖convKer κ x y‖ := by
        rw [show x - y = -(y - x) from (neg_sub _ _).symm, ObsLoads.euclNorm_neg]
        simp [e, f, convKer, sub_eq_add_neg]
      have he := funext h
      refine ⟨?_, (e.tsum_eq f).le.trans ht |> fun hl => ?_⟩
      · exact he ▸ e.summable_iff.mpr hs
      · simpa only [h] using hl

private theorem base_edgeKernel_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : StepGeometry} {φ : ℝ → ℝ} {L : ℕ} [NeZero L] {C : ℝ}
    (hS : S.IsValid φ L C) (g : Bond 0 → V) (e : Bond 0) :
    S.apply 0 g e = Real.sqrt (1 - S.c₀) • g e := by
  classical
  unfold StepGeometry.apply
  rw [tsum_eq_single (0 : Site 0 0)]
  · simp [hS.base, ite_smul]
  · intro y hy
    simp [hS.base, hy]

theorem periodEnergy_folded {A : ℕ → ℝ} {F : FormClass} (φ : ℝ → ℝ)
    (L : ℕ) [NeZero L] (S : StepGeometry) {C_L : ℝ}
    (hS : S.IsValid φ L C_L) (hc₀ : S.c₀ ≤ 1) (hg : (ordinaryGrid φ L).IsRegular A)
    (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ) (hκ : ∀ i, IsForm F (κ i))
    (hκ₀ : κ 0 = laplaceForm) (hC : IsFreeTower (fun _ => ordinaryGrid φ L) κ C)
    (a c : ℕ) [NeZero a] [NeZero c] (ha : 3 ≤ a) {n : ℕ}
    (b : ℝ) (q : Config (Site a c) n) :
    let T := Periods.square a c
    periodEnergy T.proj b q =
      b / 2 * ∑ x, inner ℝ (q x : Amb n)
        (∑ y, foldKernel T.lift T.proj (convKer (κ 0)) x y • (q y : Amb n)) := by
  intro T
  rw [← rectangleKineticVector φ L S hS hg κ C hκ hκ₀ hC 0 a c ha q]
  have hTerm (e : EdgeOf (Site a c)) :
      S.c₀ * ‖T.diff q e‖ ^ 2 + ‖S.apply 0 (bondDiff (T.extend q)) (T.liftBond e)‖ ^ 2 =
      ‖T.diff q e‖ ^ 2 := by
    have he : (bondDiff (T.extend q)) (T.liftBond e) = T.diff q e := by
      change (q (T.proj (toLattice (Bond.tip (toPlane (T.lift e.1), e.2)))) : Amb n) -
        q (T.proj (toLattice (toPlane (T.lift e.1)))) = _
      simp only [Bond.tip, lattice_add, lattice_plane, map_add, T.proj_lift, Periods.diff,
        Periods.tip, Periods.step]
      have he' (j : Fin 2) : toLattice (step 0 0 j) = unitStep j := by
        funext μ
        fin_cases j <;> fin_cases μ <;> rfl
      rw [he']
    rw [base_edgeKernel_apply hS, he, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (sub_nonneg.mpr hc₀)]
    ring
  have he : (∑ e : EdgeOf (Site a c), (S.c₀ * ‖T.diff q e‖ ^ 2 +
      ‖S.apply 0 (bondDiff (T.extend q)) (T.liftBond e)‖ ^ 2)) =
        ∑ e : EdgeOf (Site a c), ‖T.diff q e‖ ^ 2 :=
    Finset.sum_congr rfl fun e _ => hTerm e
  rw [he]
  unfold periodEnergy
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
  conv_rhs => rw [Finset.mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  rw [Periods.diff, Periods.tip, Periods.step, norm_sub_rev]
  rfl

end SigmaModel.LocScore


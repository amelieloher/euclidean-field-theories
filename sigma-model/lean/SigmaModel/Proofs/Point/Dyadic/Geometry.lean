module

public import SigmaModel.Defs.Point.Prediction
public import SigmaModel.Proofs.Point.Square.Counting
public import SigmaModel.Proofs.Cost.AngleTensor.Ancestors
public import SigmaModel.Proofs.Spin.Means.Geometry
public import SigmaModel.Proofs.FieldLimit.DriftPatch.Geometry

/-! The microscopic support enlargement and ancestor counting, L7636 and L7650–L7653. -/

public section

namespace SigmaModel.PointDyadic

open FieldDriftPatchAux

theorem middle_proj {R m : ℕ} (x : pointMiddle (0 : Site 0 0) m) :
    toTorus R x.1 ∈ pointMiddle (0 : Site R R) m := by
  obtain ⟨a, ha, c, hc, he⟩ := CostTuples.mem_square_coords.mp x.2
  apply CostTuples.mem_square_coords.mpr
  refine ⟨a, ha, c, hc, ?_⟩
  rw [he]
  simp only [CostTuples.squareCorner, zero_add, PointLimit.toTorus_add,
    toTorus_natPair]

theorem middle_lattice_inj {R m : ℕ} (hm : m ≤ R) :
    Function.Injective (fun x : pointMiddle (0 : Site 0 0) m =>
      (Periods.square R R).proj (Bg.centeredSite x.1)) := by
  intro x y h
  apply Subtype.ext
  apply square_proj_inj ((0 : Site 0 0) + ((↑(m/4), ↑(m/4)) : Site 0 0))
    (show m/2 ≤ R by omega) x.2 y.2
  simpa [Periods.square, Bg.centeredSite, toTorus, coordInt, ZMod.valMinAbs_def_zero] using h

private theorem cast_abs_le {R : ℕ} [NeZero R] (z : ℤ) :
    (z : ZMod R).valMinAbs.natAbs ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two R _ z (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

private theorem scale_corner {L J i : ℕ} (φ : ℝ → ℝ)
    {X : TorusChain} (hc : X.IsCompatible (fun _ => ordinaryGrid φ L) J)
    (hi : i ≤ J) (y : X.Grp i) (v : Lattice) (hy : (X.per i).proj v = y) :
    (X.per 0).proj ((L^i : ℤ) • (X.per i).lift y) =
      (X.per 0).proj ((L^i : ℤ) • v) := by
  have hh := LiftBandFine.coarse_pow φ L X hc 0 i (by omega)
  have h : (X.per 0).IsCoarse (ordinaryGrid φ (L^i)) (X.per i) := by
    generalize hk : 0+i = k at hh
    have he : k = i := by omega
    clear hk
    subst k
    exact hh
  apply sub_eq_zero.mp
  rw [← map_sub, ← smul_sub]
  apply (h _).2
  refine ⟨(X.per i).lift y - v, by rw [map_sub, (X.per i).proj_lift, hy, sub_self], ?_⟩
  rw [LiftBandFine.ordinary_mat]
  rfl

theorem radius_positive {b : ℝ} (hb : 1 < b) : 1 ≤ spinRadius 1 b := by
  unfold spinRadius
  rw [one_mul, Nat.ceil_natCast]
  have h := Nat.le_ceil (Real.log b ^ 10)
  have hp := pow_pos (Real.log_pos hb) 10
  by_contra! hz
  have he : ⌈Real.log b ^ 10⌉₊ = 0 := by omega
  rw [he, Nat.cast_zero] at h
  linarith

private theorem coordinate_collar (d r : ℕ) (hd : 0 < d) (hr : 1 ≤ r)
    (x v : ℤ) (hv : x / (d : ℤ) - 6 * r ≤ v ∧ v ≤ x / (d : ℤ) + 6 * r) :
    ((d : ℤ)*v - x).natAbs ≤ 11*d*r := by
  have hdp : (0 : ℤ) < d := by exact_mod_cast hd
  have hrem : 0 ≤ x % (d : ℤ) := Int.emod_nonneg _ hdp.ne'
  have hrem' := Int.emod_lt_of_pos x hdp
  have he := Int.emod_add_mul_ediv x (d : ℤ)
  have h1 := mul_le_mul_of_nonneg_left hv.1 hdp.le
  have h2 := mul_le_mul_of_nonneg_left hv.2 hdp.le
  have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have h3 : (d : ℤ) ≤ d*r := by nlinarith
  have hab : |(d : ℤ)*v - x| ≤ 11*(d : ℤ)*r := by
    apply abs_le.mpr
    constructor <;> nlinarith
  rw [Int.abs_eq_natAbs] at hab
  exact_mod_cast hab

/-- A site of a six-radius defect window is within eleven radii, in microscopic units,
of the microscopic point whose ancestor generated that window. -/
theorem support_collar {L J i : ℕ} {T : ℕ → ℕ} [∀ k, NeZero (T k)]
    (φ : ℝ → ℝ) (hL : 0 < L)
    (hc : (rectChain T T).IsCompatible (fun _ => ordinaryGrid φ L) J) (hi : i ≤ J)
    (m r : ℕ) (hr : 1 ≤ r) (x : pointMiddle (0 : Site 0 0) m)
    (y : Site (T i) (T i)) (v : Lattice)
    (hv : v ∈ spinWindow (ancestor (fun _ => ordinaryGrid φ L) 0
      (Bg.centeredSite x.1) i) (6*r)) (hy : (Periods.square (T i) (T i)).proj v = y) :
    ∃ z ∈ pointMiddle (0 : Site (T 0) (T 0)) m, siteMaxDist
      ((Periods.square (T 0) (T 0)).proj ((L^i : ℤ) • (Periods.square (T i) (T i)).lift y)) z
        ≤ 11*L^i*r := by
  refine ⟨toTorus (T 0) x.1, middle_proj x, ?_⟩
  have hc' := scale_corner φ hc hi y v hy
  change (Periods.square (T 0) (T 0)).proj _ = _ at hc'
  rw [hc']
  have hb (a : Fin 2) : ((L^i : ℤ)*v a - Bg.centeredSite x.1 a).natAbs ≤ 11*L^i*r := by
    apply coordinate_collar (L^i) r (pow_pos hL _) hr
    have hw := (Fintype.mem_piFinset.mp hv a)
    rw [Finset.mem_Icc, SpinMeanProof.ancestor_coord φ hL] at hw
    push_cast at hw ⊢
    exact hw
  unfold siteMaxDist
  apply max_le
  · have h := cast_abs_le (R := T 0) ((L^i : ℤ)*v 0 - Bg.centeredSite x.1 0)
    push_cast at h
    simpa [Periods.square, Bg.centeredSite, toTorus, coordInt, ZMod.valMinAbs_def_zero] using
      h.trans (hb 0)
  · have h := cast_abs_le (R := T 0) ((L^i : ℤ)*v 1 - Bg.centeredSite x.1 1)
    push_cast at h
    simpa [Periods.square, Bg.centeredSite, toTorus, coordInt, ZMod.valMinAbs_def_zero] using
      h.trans (hb 1)

/-- The two counting norms for an injective list of microscopic sites. -/
theorem ancestor_count {I : Type} [Fintype I] {X : TorusChain} {φ : ℝ → ℝ} {L J i : ℕ}
    (hL : 0 < L) (hc : X.IsCompatible (fun _ => ordinaryGrid φ L) J) (hi : i ≤ J)
    (x : I → Lattice) (hx : Function.Injective (fun z => (X.per 0).proj (x z)))
    (c : I → ℝ) :
    open Classical in
    let Γ := fun y : X.Grp i => ∑ z, if (X.per i).proj
      (ancestor (fun _ => ordinaryGrid φ L) 0 (x z) i) = y then |c z| else 0
    Real.sqrt (∑ y, (Γ y)^2) ≤ min (∑ z, |c z|) ((L : ℝ)^i * Real.sqrt (∑ z, (c z)^2)) := by
  classical
  intro Γ
  let e : X.Grp i ≃ X.Grp (0+i) := Equiv.cast (congrArg X.Grp (Nat.zero_add i).symm)
  let o := fun z : I => (X.per i).proj (ancestor (fun _ => ordinaryGrid φ L) 0 (x z) i)
  have hp (z : I) : X.liftAncestor (fun _ => ordinaryGrid φ L) 0 i ((X.per 0).proj (x z)) =
      e (o z) := by
    rw [LiftBandFine.ancestor_project hL hc 0 i (by omega)]
    have key (a b : ℕ) (h : a = b) (v : Lattice) :
        (X.per b).proj v = Equiv.cast (congrArg X.Grp h) ((X.per a).proj v) := by
      subst b
      rfl
    exact key _ _ (Nat.zero_add i).symm _
  have hcard (y : X.Grp i) : ((Finset.univ.filter (fun z => o z = y)).card : ℝ)
      ≤ ((L : ℝ)^i)^2 := by
    let A := Finset.univ.filter (fun u : X.Grp 0 =>
      X.liftAncestor (fun _ => ordinaryGrid φ L) 0 i u = e y)
    have h1 : (Finset.univ.filter (fun z => o z = y)).card ≤ A.card := by
      apply Finset.card_le_card_of_injOn (fun z => (X.per 0).proj (x z))
      · intro z hz
        have h := (Finset.mem_filter.mp hz).2
        simp [A, hp, h]
      · exact hx.injOn
    have h2 := CostAngleTensor.ancestor_fibre_card hL hc 0 i (by omega) (e y)
    rw [← pow_mul, mul_comm i 2, ← h2]
    exact_mod_cast h1
  simpa only [Γ, o, ← Finset.sum_filter] using
    PointCounting.grouped_sqrt_sum Finset.univ o c ((L : ℝ)^i) (by positivity) hcard

theorem ancestor_count_grid {I : Type} [Fintype I] {X : TorusChain}
    {g : ℕ → StepGrid} {φ : ℝ → ℝ} {L J i : ℕ}
    (hg : g = fun _ => ordinaryGrid φ L) (hL : 0 < L)
    (hc : X.IsCompatible g J) (hi : i ≤ J)
    (x : I → Lattice) (hx : Function.Injective (fun z => (X.per 0).proj (x z)))
    (c : I → ℝ) :
    open Classical in
    let Γ := fun y : X.Grp i => ∑ z, if (X.per i).proj
      (ancestor g 0 (x z) i) = y then |c z| else 0
    Real.sqrt (∑ y, (Γ y)^2) ≤ min (∑ z, |c z|) ((L : ℝ)^i * Real.sqrt (∑ z, (c z)^2)) := by
  subst g
  exact ancestor_count hL hc hi x hx c

end SigmaModel.PointDyadic



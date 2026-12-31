module

public import SigmaModel.Proofs.Cal.ScalarBump.Observables
public import SigmaModel.Proofs.Cal.ConstantSupport
public import SigmaModel.Proofs.Spin.SameAncestor.RankOne
public import SigmaModel.Statements.Cal.Cancel

/-!
# The scalar of one bump and the cancellation test, for `CalScalarBump`

P2:L5113–5124. At a constant coarse field both conditional observables are multiples of the
spin, so the ratio `λ` makes the test vanish there.
-/

public section

namespace SigmaModel.CalScalarBump

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal RealInnerProductSpace

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {E : Reference D true} {r : Rules}

/-- A fixed point of the sphere. -/
@[expose] noncomputable def north (hs : s.Valid) : Sph s.n :=
  ⟨EuclideanSpace.single ⟨0, lt_of_lt_of_le (by norm_num) hs.1⟩ 1,
    mem_sphere_zero_iff_norm.2 (by simp)⟩

/-- The constant field of level `l`. -/
@[expose] def constField {s : Schedule} (l : Fin (s.J+1)) (e : Sph s.n) : Level s true l :=
  fun _ => e

theorem const_mem (hr : r.Valid) (hE : E.Valid r) (l : Fin (s.J+1)) (e : Sph s.n) :
    constField l e ∈ levelSupport D r.t true l := by
  let := s.levelNeZero hs true l
  have h0 (b : Bond (s.sideAt true l)) : chord (constField l e) b = 0 := by
    simp [chord, constField]
  have hp : (Compact.p : ℝ) ≠ 0 := by norm_num [Compact.p]
  have hτ : 0 < r.t.τ := (guards hE l).1.2.2.2.2.1
  refine CalConstantSupport.proof s hs D r hr hE.1 true l _ (fun b => ?_) (fun x => ?_)
  · rw [h0]
    exact hτ
  · have hz : r.t.Ezero (constField l e) x = 0 := by
      unfold Tests.Ezero
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [h0, Real.zero_rpow hp]
      simp
    unfold Tests.χ
    rw [hz, zero_div]
    exact r.t.cut.one 0 zero_le_one

/-- The ratio of the two conditional means at the constant field. -/
@[expose] noncomputable def ratio (E : Reference D true) (r : Rules) (i w : Fin (s.J+1)) : ℝ :=
  ⟪(north hs : Amb s.n), G0 E r i w (0, 0) (constField w (north hs))⟫ /
    ⟪(north hs : Amb s.n), G1 E r i w (0, 0) (constField w (north hs))⟫

/-- A field on the coarse level which commutes with translations and rotations is, at constant
configurations, a fixed multiple of the spin. -/
theorem align (hr : r.Valid) (hE : E.Valid r) {w : Fin (s.J+1)}
    (H : s.LevelSite true w → Level s true w → Amb s.n)
    (hshift : ∀ x c, ∀ V ∈ levelSupport D r.t true w, H x (shift c V) = H (x + c) V)
    (hrot : ∀ x (a : Amb s.n ≃ₗᵢ[ℝ] Amb s.n), ∀ V ∈ levelSupport D r.t true w,
      H x (rotConfig a V) = a (H x V))
    (x : s.LevelSite true w) (e : Sph s.n) :
    H x (constField w e) =
      ⟪(north hs : Amb s.n), H (0, 0) (constField w (north hs))⟫ • (e : Amb s.n) := by
  have hmem (e : Sph s.n) := const_mem (hs := hs) (D := D) hr hE w e
  have htr (e : Sph s.n) : H x (constField w e) = H (0, 0) (constField w e) := by
    have h := hshift (0, 0) x _ (hmem e)
    have h0 : ((0, 0) : s.LevelSite true w) + x = x :=
      zero_add (M := ZMod (s.sideAt true w) × ZMod (s.sideAt true w)) x
    rw [h0] at h
    exact h.symm
  set n := (north hs : Amb s.n) with hn
  have hn1 : ‖n‖ = 1 := mem_sphere_zero_iff_norm.1 (north hs).2
  set v := H (0, 0) (constField w (north hs)) with hv
  have hpar : v = ⟪n, v⟫ • n := by
    have hfix : (ℝ ∙ n).reflection n = n :=
      (Submodule.reflection_eq_self_iff _).2 (Submodule.mem_span_singleton_self n)
    have hc : rotConfig (ℝ ∙ n).reflection (constField w (north hs)) = constField w (north hs) :=
      funext fun _ => Subtype.ext hfix
    have h := hrot (0, 0) (ℝ ∙ n).reflection _ (hmem (north hs))
    rw [hc] at h
    have hm : v ∈ ℝ ∙ n := (Submodule.reflection_eq_self_iff _).1 h.symm
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hm
    rw [← ht, real_inner_smul_right, real_inner_self_eq_norm_sq, hn1, one_pow, mul_one]
  have he : ‖(e : Amb s.n)‖ = 1 := mem_sphere_zero_iff_norm.1 e.2
  have hmap : (ℝ ∙ (n - (e : Amb s.n)))ᗮ.reflection n = e :=
    Submodule.reflection_sub (by rw [hn1, he])
  have hc : rotConfig (ℝ ∙ (n - (e : Amb s.n)))ᗮ.reflection (constField w (north hs)) =
      constField w e :=
    funext fun _ => Subtype.ext hmap
  rw [htr, ← hc, hrot (0, 0) _ _ (hmem (north hs)), ← hv]
  conv_lhs => rw [hpar]
  rw [map_smul, hmap]

theorem G0_const (hr : r.Valid) (hE : E.Valid r) (hsupp : StepSupport E r) {i w : Fin (s.J+1)}
    (hiw : i ≤ w) (x : s.LevelSite true w) (e : Sph s.n) :
    G0 E r i w x (constField w e) =
      ⟪(north hs : Amb s.n), G0 E r i w (0, 0) (constField w (north hs))⟫ • (e : Amb s.n) := by
  refine align hr hE (G0 E r i w) (fun x c V hV => ?_)
    (fun x a V hV => G0_rot hr hE hsupp i w x a V hV) x e
  have h := G0_shift hr hE hsupp hiw le_rfl x c V hV
  rwa [lift_self hs] at h

theorem G1_const (hr : r.Valid) (hE : E.Valid r) (hsupp : StepSupport E r) {i w : Fin (s.J+1)}
    (hiw : i ≤ w) (x : s.LevelSite true w) (e : Sph s.n) :
    G1 E r i w x (constField w e) =
      ⟪(north hs : Amb s.n), G1 E r i w (0, 0) (constField w (north hs))⟫ • (e : Amb s.n) := by
  refine align hr hE (G1 E r i w) (fun x c V hV => ?_)
    (fun x a V hV => G1_rot hr hE hsupp i w hiw x a V hV) x e
  have h := G1_shift hr hE hsupp hiw le_rfl x c V hV
  rwa [lift_self hs] at h

/-- The rank-one test of the cancellation lemma. -/
@[expose] noncomputable def test (E : Reference D true) (r : Rules) (i : Fin (s.J+1)) (lam : ℝ) :
    TensorTests s 1 :=
  fun k x W => (SpinSameAncestor.rankOneIso s.n).symm (G0 E r i k x W - lam • G1 E r i k x W)

theorem norm_test (i k : Fin (s.J+1)) (lam : ℝ) (x : s.LevelSite true k) (W : Level s true k) :
    ‖test E r i lam k x W‖ = ‖G0 E r i k x W - lam • G1 E r i k x W‖ :=
  LinearIsometryEquiv.norm_map _ _

theorem test_const (hr : r.Valid) (hE : E.Valid r) (hsupp : StepSupport E r) {i w : Fin (s.J+1)}
    (hiw : i ≤ w)
    (h1 : ⟪(north hs : Amb s.n), G1 E r i w (0, 0) (constField w (north hs))⟫ ≠ 0)
    (x : s.LevelSite true w) (e : Sph s.n) :
    test E r i (ratio E r i w) w x (fun _ => e) = 0 := by
  have h : G0 E r i w x (constField w e) - ratio E r i w • G1 E r i w x (constField w e) = 0 := by
    rw [G0_const hr hE hsupp hiw, G1_const hr hE hsupp hiw, smul_smul, ratio,
      div_mul_cancel₀ _ h1, sub_self]
  exact (congrArg (SpinSameAncestor.rankOneIso s.n).symm h).trans (map_zero _)

theorem rankOne_rot {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (T : Tensor n 1) :
    SpinSameAncestor.rankOneIso n (Bg.tensorRot g T) =
      g (SpinSameAncestor.rankOneIso n T) := by
  have hc (S : Tensor n 1) (i : Fin n) :
      SpinSameAncestor.rankOneIso n S i = S (fun _ => i) := by
    rw [← SpinSameAncestor.rankOne_eq_iso]
    rfl
  have hsum : SpinSameAncestor.rankOneIso n T =
      ∑ c : Fin n, T (fun _ => c) • EuclideanSpace.single c (1 : ℝ) := by
    ext i
    rw [hc]
    simp [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ]
  ext i
  rw [hc, hsum, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  change ∑ j : Fin 1 → Fin n, T j * ∏ a, g (EuclideanSpace.single (j a) 1) ((fun _ => i) a) = _
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun j => ?_
  have hj : j = fun _ => j 0 := funext fun a => by rw [Subsingleton.elim a 0]
  rw [Fin.prod_univ_one]
  change T j * _ = T (fun _ => j 0) * _
  rw [← hj]
  rfl

theorem test_rot (hr : r.Valid) (hE : E.Valid r) (hsupp : StepSupport E r) {i k : Fin (s.J+1)}
    (hik : i ≤ k) (lam : ℝ) (x : s.LevelSite true k) (g : Amb s.n ≃ₗᵢ[ℝ] Amb s.n)
    (V : Level s true k) (hV : V ∈ levelSupport D r.t true k) :
    test E r i lam k x (rotConfig g V) = Bg.tensorRot g (test E r i lam k x V) := by
  refine (SpinSameAncestor.rankOneIso s.n).injective ?_
  rw [rankOne_rot]
  unfold test
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    G0_rot hr hE hsupp i k x g V hV, G1_rot hr hE hsupp i k hik x g V hV, map_sub, map_smul]

theorem mem_symTraceless_one {n : ℕ} (T : Tensor n 1) : T ∈ symTraceless n 1 := by
  refine ⟨fun σ I => ?_, fun a b hab _ => absurd (Subsingleton.elim a b) hab⟩
  have h : I ∘ σ = I := funext fun a => by
    simp only [Function.comp, Subsingleton.elim (σ a) a]
  rw [h]

theorem integral_test_step {i : Fin (s.J+1)} (hr : r.Valid) (hE : E.Valid r) (lam : ℝ)
    (k : Fin (s.J+1)) (hik : i ≤ k) (x : s.LevelSite true k) (μ : Measure (Level s true k))
    [IsFiniteMeasure μ] :
    ∫ W, test E r i lam k x W ∂μ = (SpinSameAncestor.rankOneIso s.n).symm
      (∫ W, G0 E r i k x W ∂μ - lam • ∫ W, G1 E r i k x W ∂μ) := by
  have h0 : Integrable (G0 E r i k x) μ :=
    integrable_G (measurable_G0 i k x) (norm_G0_le hr hE hik x) μ
  have h1 : Integrable (G1 E r i k x) μ :=
    integrable_G (measurable_G1 i k x) (norm_G1_le hr hE hik x) μ
  rw [← integral_smul, ← integral_sub h0 (h1.fun_smul lam)]
  exact (SpinSameAncestor.rankOneIso s.n).symm.toContinuousLinearEquiv.integral_comp_comm _

theorem test_step (hr : r.Valid) (hE : E.Valid r) (i : Fin (s.J+1)) (lam : ℝ) (k : Fin s.J)
    (hik : i ≤ k.castSucc) (V : Level s true k.succ)
    (hV : V ∈ levelSupport D r.t true k.succ) (y : s.LevelSite true k.succ) :
    test E r i lam k.succ y V = bumpAverage s hs true r.φ k.castSucc k.succ
      (fun x => ∫ W, test E r i lam k.castSucc x W ∂E.reverse.steps k V) y := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (Level s true k.castSucc), μ = E.reverse.steps k V :=
    ⟨_, rfl⟩
  have : IsProbabilityMeasure μ := hμ ▸ steps_prob hE k V
  have hstep : (fun x => ∫ W, test E r i lam k.castSucc x W ∂E.reverse.steps k V) =
      fun x => (SpinSameAncestor.rankOneIso s.n).symm
        (∫ W, G0 E r i k.castSucc x W ∂μ - lam • ∫ W, G1 E r i k.castSucc x W ∂μ) := by
    funext x
    rw [← integral_test_step hr hE lam _ hik, hμ]
    rfl
  have h0 : G0 E r i k.succ y V = bumpAverage s hs true r.φ k.castSucc k.succ
      (fun x => ∫ W, G0 E r i k.castSucc x W ∂μ) y := by
    rw [hμ]
    exact G0_step hr hE i k hik V hV y
  have h1 : G1 E r i k.succ y V = bumpAverage s hs true r.φ k.castSucc k.succ
      (fun x => ∫ W, G1 E r i k.castSucc x W ∂μ) y := by
    rw [hμ]
    exact G1_step hr hE i k hik V hV y
  rw [hstep]
  unfold test
  rw [h0, h1]
  unfold bumpAverage
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_comm lam, ← smul_sub, map_smul]

theorem test_propagation (hr : r.Valid) (hE : E.Valid r) (hsupp : StepSupport E r)
    (i w : Fin (s.J+1)) (lam : ℝ) :
    TestPropagation r E (some true) (fun _ _ => (0, 0)) 1 i w (test E r i lam) := by
  refine ⟨fun h => by simp at h, fun _ k hik _ x a V hV => ?_,
    fun k hik _ y V hV => test_step hr hE i lam k hik V hV y⟩
  have h0 := G0_shift hr hE hsupp hik le_rfl (x + a) (-a : s.LevelSite true k) V hV
  have h1 := G1_shift hr hE hsupp hik le_rfl (x + a) (-a : s.LevelSite true k) V hV
  rw [lift_self hs] at h0 h1
  have hx : x + a + -a = x :=
    add_neg_cancel_right (G := ZMod (s.sideAt true k) × ZMod (s.sideAt true k)) x a
  rw [hx] at h0 h1
  have hV' : (fun z => V (z - a)) = shift (-a : s.LevelSite true k) V :=
    funext fun z => congrArg V
      (sub_eq_add_neg (G := ZMod (s.sideAt true k) × ZMod (s.sideAt true k)) z a)
  unfold test
  rw [hV', h0, h1]

end SigmaModel.CalScalarBump

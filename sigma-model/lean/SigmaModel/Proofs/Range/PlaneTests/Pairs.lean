module

public import SigmaModel.Statements.Range.Tests
public import SigmaModel.Proofs.Point.SlowTests.Cylinder
public import SigmaModel.Proofs.Range.PlaneTests.Local

/-!
# The centred planar tests of u.range.plane-pair and their torus lifts

P2:L6363, L6462–6475. A planar local observable is centred by a constant, read in the
plane or on a torus, and turned into a pair of the gradient graph.
-/

public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace SigmaModel.RangePlaneTests

variable {n R : ℕ}

instance (β : ℝ) (t w : ℕ) [NeZero t] [NeZero w] : IsFiniteMeasure (torusLaw β t w n) := by
  refine ⟨?_⟩
  unfold torusLaw normalize
  rw [Measure.smul_apply, smul_eq_mul]
  exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top

/-- `F - b` in the plane. -/
def shift (F : LocalFun (Site 0 0) n) (b : ℂ) : LocalFun (Site 0 0) n :=
  ⟨F.sites, fun u => F.toFun u - b, F.smooth.sub contDiff_const⟩

/-- `F - b` read on the torus of side `R`. -/
def lift (R : ℕ) (F : LocalFun (Site 0 0) n) (b : ℂ) : LocalFun (Site R R) n :=
  ⟨F.sites.image (toTorus R),
    fun u => F.toFun (fun x => u ⟨toTorus R x, Finset.mem_image_of_mem _ x.2⟩) - b,
    (F.smooth.comp (contDiff_pi.2 fun _ => contDiff_apply ℝ (Amb n) _)).sub contDiff_const⟩

@[simp] theorem shift_val (F : LocalFun (Site 0 0) n) (b : ℂ) (q : Config (Site 0 0) n) :
    (shift F b).val q = F.val q - b := (rfl)

@[simp] theorem lift_val (F : LocalFun (Site 0 0) n) (b : ℂ) (q : Config (Site R R) n) :
    (lift R F b).val q = F.val (q ∘ toTorus R) - b := (rfl)

@[simp] theorem shift_sites (F : LocalFun (Site 0 0) n) (b : ℂ) :
    (shift F b).sites = F.sites := (rfl)

/-- The mean of `F` in the plane law. -/
@[expose] noncomputable def planeMean (μ : Measure (Config (Site 0 0) n))
    (F : LocalFun (Site 0 0) n) : ℂ :=
  ∫ q, F.val q ∂μ

/-- The mean of `F` on the torus of side `m + 3`. -/
@[expose] noncomputable def torusMean (β : ℝ) (m : ℕ) (F : LocalFun (Site 0 0) n) : ℂ :=
  ∫ η, F.val (η ∘ toTorus (m + 3)) ∂torusLaw β (m + 3) (m + 3) n

/-- The graph pair of `F - b` in the plane. -/
noncomputable def planePair (μ : Measure (Config (Site 0 0) n)) [IsFiniteMeasure μ]
    (F : LocalFun (Site 0 0) n) (b : ℂ) : RangeState μ :=
  PointSlow.cylinderPair μ (shift F b)

/-- The graph pair of `F - b` on the torus of side `m + 3`. -/
noncomputable def torusPair (β : ℝ) (m : ℕ) (F : LocalFun (Site 0 0) n) (b : ℂ) :
    RangeState (torusLaw β (m + 3) (m + 3) n) :=
  PointSlow.cylinderPair (torusLaw β (m + 3) (m + 3) n) (lift (m + 3) F b)

theorem planePair_val (μ : Measure (Config (Site 0 0) n)) [IsFiniteMeasure μ]
    (F : LocalFun (Site 0 0) n) (b : ℂ) :
    (planePair μ F b).fst =ᵐ[μ] fun q => F.val q - b :=
  PointSlow.cylinderPair_val μ (shift F b)

theorem torusPair_val (β : ℝ) (m : ℕ) (F : LocalFun (Site 0 0) n) (b : ℂ) :
    (torusPair β m F b).fst =ᵐ[torusLaw β (m + 3) (m + 3) n]
      fun q => F.val (q ∘ toTorus (m + 3)) - b :=
  PointSlow.cylinderPair_val _ (lift (m + 3) F b)

theorem planePair_mem (μ : Measure (Config (Site 0 0) n)) [IsFiniteMeasure μ]
    (F : LocalFun (Site 0 0) n) (b : ℂ) : planePair μ F b ∈ gradGraph μ :=
  PointSlow.cylinderPair_mem μ _

theorem torusPair_mem (β : ℝ) (m : ℕ) (F : LocalFun (Site 0 0) n) (b : ℂ) :
    torusPair β m F b ∈ gradGraph (torusLaw β (m + 3) (m + 3) n) :=
  PointSlow.cylinderPair_mem _ _

/-! ### Gradient energies -/

/-- The gradient energy density of a planar observable. -/
noncomputable def density (F : LocalFun (Site 0 0) n) (q : Config (Site 0 0) n) : ℝ :=
  ∑ x ∈ F.sites, ‖F.grad q x‖ ^ 2

theorem continuous_density (F : LocalFun (Site 0 0) n) : Continuous (density F) :=
  continuous_finsetSum _ fun x _ => (ModelClosable.continuous_grad F x).norm.pow 2

theorem density_congr (F : LocalFun (Site 0 0) n) (q q' : Config (Site 0 0) n)
    (h : ∀ x ∈ F.sites, q x = q' x) : density F q = density F q' :=
  Finset.sum_congr rfl fun _ hx => by rw [F.grad_congr h hx]

theorem planePair_energy (μ : Measure (Config (Site 0 0) n)) [IsFiniteMeasure μ]
    (F : LocalFun (Site 0 0) n) (b : ℂ) :
    ‖(planePair μ F b).snd‖ ^ 2 = ∫ q, density F q ∂μ := by
  rw [planePair, PointSlow.cylinderPair_energy]
  refine integral_congr_ae (.of_forall fun q => Finset.sum_congr rfl fun x hx => ?_)
  have h := PointSlow.grad_pull F (shift F b) id Function.injective_id.injOn b
    (fun _ => rfl) q x hx
  exact congrArg (fun v => ‖v‖ ^ 2) h

theorem torusPair_energy (β : ℝ) (m : ℕ) (F : LocalFun (Site 0 0) n) (b : ℂ)
    (hinj : InjOn (toTorus (m + 3)) F.sites) :
    ‖(torusPair β m F b).snd‖ ^ 2 =
      ∫ q, density F (q ∘ toTorus (m + 3)) ∂torusLaw β (m + 3) (m + 3) n := by
  rw [torusPair, PointSlow.cylinderPair_energy]
  refine integral_congr_ae (.of_forall fun q => ?_)
  change ∑ y ∈ F.sites.image (toTorus (m + 3)), ‖(lift (m + 3) F b).grad q y‖ ^ 2 = _
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [PointSlow.grad_pull F (lift (m + 3) F b) (toTorus (m + 3)) hinj b (fun _ => rfl) q x hx]

/-! ### Injectivity, uniqueness of pairs, invariance -/

/-- A projection which keeps the graph distances of a set is injective on it. -/
theorem injOn_of_siteDist (S : Finset (Site 0 0))
    (h : ∀ x ∈ S, ∀ y ∈ S, siteDist (toTorus R x) (toTorus R y) = siteDist x y) :
    InjOn (toTorus R) S := by
  intro x hx y hy hxy
  have h' := h x hx y hy
  rw [hxy] at h'
  have h0 : siteDist x y = 0 := by
    rw [← h']
    unfold siteDist
    rw [sub_self, sub_self, ZMod.valMinAbs_zero]
    rfl
  unfold siteDist at h0
  have h1 := (ZMod.valMinAbs_eq_zero _).1 (Int.natAbs_eq_zero.1 (Nat.add_eq_zero_iff.1 h0).1)
  have h2 := (ZMod.valMinAbs_eq_zero _).1 (Int.natAbs_eq_zero.1 (Nat.add_eq_zero_iff.1 h0).2)
  exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)

/-- In a closed gradient graph the function determines the gradient. -/
theorem eq_of_fst_eq {ι : Type*} [MeasurableSpace ι] {μ : Measure (Config ι n)}
    (hcl : Bg.Spectrum.IsClosedGraph (gradGraph μ)) (p q : RangeState μ)
    (hp : p ∈ gradGraph μ) (hq : q ∈ gradGraph μ) (h : p.fst = q.fst) : p = q := by
  have he : p - q = WithLp.toLp 2 ((0 : FunL2 μ), p.snd - q.snd) := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (sub_eq_zero.2 h) rfl
  have hd := (gradGraph μ).sub_mem hp hq
  rw [he] at hd
  apply WithLp.ofLp_injective 2
  exact Prod.ext h (sub_eq_zero.1 (hcl.single_valued _ hd))

/-- A real invariant torus lift makes the planar observable invariant, with constant
imaginary part. -/
private theorem real_invariant (F : LocalFun (Site 0 0) n) (b : ℂ)
    (hinj : InjOn (toTorus R) F.sites) (K : LocalFun (Site R R) n)
    (hre : ∀ q, (K.val q).im = 0)
    (hinv : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, K.val (rotConfig g q) = K.val q)
    (h : ∀ q, F.val (q ∘ toTorus R) - b = K.val q) :
    (∀ q, (F.val q).im = b.im) ∧
      ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, F.val (rotConfig g q) = F.val q := by
  have key (q : Config (Site 0 0) n) : ∃ p : Config (Site R R) n,
      ∀ x ∈ F.sites, p (toTorus R x) = q x := by
    have hi : Function.Injective fun x : F.sites => toTorus R x :=
      fun x y hxy => Subtype.ext (hinj x.2 y.2 hxy)
    exact ⟨Function.extend (fun x : F.sites => toTorus R x) (fun x => q x) fun _ => q 0,
      fun x hx => hi.extend_apply _ _ ⟨x, hx⟩⟩
  constructor
  · intro q
    obtain ⟨p, hp⟩ := key q
    have h1 : F.val (p ∘ toTorus R) = F.val q := F.val_congr hp
    have h2 := congrArg Complex.im (h p)
    rw [h1, hre p, Complex.sub_im] at h2
    exact sub_eq_zero.1 h2
  · intro g q
    obtain ⟨p, hp⟩ := key q
    have h1 : F.val (p ∘ toTorus R) = F.val q := F.val_congr hp
    have h2 : F.val (rotConfig g p ∘ toTorus R) = F.val (rotConfig g q) :=
      F.val_congr fun x hx => by
        change rotSpin g (p (toTorus R x)) = rotSpin g (q x)
        rw [hp x hx]
    have h3 := (h (rotConfig g p)).trans ((hinv g p).trans (h p).symm)
    rw [h1, h2] at h3
    exact sub_left_inj.1 h3

/-- An invariant test on one torus without wrapping gives the centred invariant test
in the plane. -/
theorem planePair_invariant (hn : 0 < n) (β : ℝ) (m : ℕ) (μ : Measure (Config (Site 0 0) n))
    [IsProbabilityMeasure μ] (H : LocalFun (Site 0 0) n)
    (hinj : InjOn (toTorus (m + 3)) H.sites) (b : ℂ)
    (A : Finset (Site (m + 3) (m + 3)))
    (h : IsInvariantTest (torusLaw β (m + 3) (m + 3) n) A (torusPair β m H b)) :
    IsInvariantTest μ H.sites (planePair μ H (planeMean μ H)) := by
  obtain ⟨K, _, hre, hinv, _, hKv, _⟩ := h
  have := torusLaw_openPos hn β (m + 3) (m + 3)
  have hae : (lift (m + 3) H b).val =ᵐ[torusLaw β (m + 3) (m + 3) n] K.val :=
    (PointSlow.cylinderPair_val _ (lift (m + 3) H b)).symm.trans hKv
  have heq : (lift (m + 3) H b).val = K.val :=
    (Continuous.ae_eq_iff_eq _ (ModelClosable.continuous_val _)
      (ModelClosable.continuous_val _)).1 hae
  obtain ⟨him, hrot⟩ := real_invariant H b hinj K hre hinv (congrFun heq)
  have hi : Integrable H.val μ :=
    ReflectionNeighbour.compact_integrable (ModelClosable.continuous_val H)
  have hmim : (planeMean μ H).im = b.im := by
    have h1 : ∫ q, (H.val q).im ∂μ = (planeMean μ H).im := integral_im hi
    rw [← h1]
    simp [him]
  refine ⟨shift H (planeMean μ H), subset_rfl, ?_, ?_, ?_,
    PointSlow.cylinderPair_val μ _, PointSlow.cylinderPair_grad μ _⟩
  · intro q
    rw [shift_val, Complex.sub_im, him, hmim, sub_self]
  · intro r q
    rw [shift_val, shift_val, hrot]
  · simp only [shift_val]
    rw [integral_sub hi (integrable_const _)]
    simp [planeMean]

end SigmaModel.RangePlaneTests

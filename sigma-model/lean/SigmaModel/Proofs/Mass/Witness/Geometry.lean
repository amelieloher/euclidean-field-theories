module

public import SigmaModel.Statements.Mass.Plane

/-! The common angle readout and half-plane placement, L6629–L6631. -/

public section

open MeasureTheory

namespace SigmaModel.MassPlaneWitness

noncomputable section

/-- Read the uncentred chord with the same natural offsets on every period. -/
@[expose] def rawTest {n R ℓ : ℕ} (y : (MobOffset ℓ → Amb n) → Amb n) (α : ℝ)
    (m a : ℕ) (q : Config (Site R R) n) : ℝ :=
  massChord α (y fun d => q ((d.1.val : ZMod R), ((a + d.2.val : ℕ) : ZMod R)))
    (y fun d => q (((m * ℓ + d.1.val : ℕ) : ZMod R), ((a + d.2.val : ℕ) : ZMod R)))

theorem rawTest_eq {n R ℓ : ℕ} (y : (MobOffset ℓ → Amb n) → Amb n) (α : ℝ)
    (m a : ℕ) (q : Config (Site R R) n) :
    rawTest y α m a q =
      massAngleRaw y α (0, (a : ZMod R)) (massAngleLong ℓ m) (ambient q) := by
  simp [rawTest, massAngleRaw, mobSite, massAngleLong, ambient, add_comm]

theorem rawTest_unfold {n R ℓ : ℕ} (y : (MobOffset ℓ → Amb n) → Amb n) (α : ℝ)
    (m a : ℕ) (q : Config (Site R R) n) :
    rawTest y α m a (q ∘ toTorus R) = rawTest y α m a q := by
  have h (a b : ℕ) : toTorus R ((a : ZMod 0), (b : ZMod 0)) =
      ((a : ZMod R), (b : ZMod R)) := by
    change (((a : ℤ) : ZMod R), ((b : ℤ) : ZMod R)) = _
    simp
  simp only [rawTest, Function.comp_apply, h]

private def readPlane {n R : ℕ} (q : Config (Site 0 0) n) : Config (Site R R) n :=
  fun x => q ((x.1.val : ZMod 0), (x.2.val : ZMod 0))

private theorem rawTest_plane_eq {n R ℓ : ℕ} (y : (MobOffset ℓ → Amb n) → Amb n) (α : ℝ)
    (m a : ℕ) (hR : m * ℓ + ℓ ≤ R) (ha : a + ℓ ≤ R)
    (q : Config (Site 0 0) n) :
    rawTest y α m a q = rawTest y α m a (readPlane (R := R) q) := by
  have h1 (d : MobOffset ℓ) : d.1.val < R := by
    have := d.1.isLt
    omega
  have h2 (d : MobOffset ℓ) : m * ℓ + d.1.val < R := by
    have := d.1.isLt
    omega
  have h3 (d : MobOffset ℓ) : a + d.2.val < R := by
    have := d.2.isLt
    omega
  simp only [rawTest, readPlane, ZMod.val_natCast_of_lt (h1 _),
    ZMod.val_natCast_of_lt (h2 _), ZMod.val_natCast_of_lt (h3 _)]

/-- A single sufficiently large torus supplies continuity and invariance for the plane readout. -/
theorem rawTest_plane_properties {n R ℓ : ℕ} (y : (MobOffset ℓ → Amb n) → Amb n)
    (α : ℝ) (m a : ℕ) (hR : m * ℓ + ℓ ≤ R) (ha : a + ℓ ≤ R)
    (hc : Continuous (rawTest (R := R) y α m a))
    (hi : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q,
      rawTest (R := R) y α m a (rotConfig g q) = rawTest y α m a q) :
    Continuous (rawTest (R := 0) y α m a) ∧ IsOInvariant (rawTest y α m a) := by
  have he : rawTest (R := 0) y α m a = rawTest (R := R) y α m a ∘ readPlane := by
    funext q
    exact rawTest_plane_eq y α m a hR ha q
  rw [he]
  refine ⟨hc.comp (continuous_pi fun _ => continuous_apply _), fun g q => ?_⟩
  exact hi g (readPlane q)

/-- Reindexing a continuous function of finitely many offsets preserves half-locality
when every read site is in the positive half-plane. -/
theorem rawTest_halfLocal {n ℓ : ℕ} {y : (MobOffset ℓ → Amb n) → Amb n} {α : ℝ}
    {m : ℕ} (hc : Continuous (rawTest (R := 0) y α m 0))
    (σ : Site 0 0 → Site 0 0)
    (hσ : ∀ d : MobOffset ℓ,
      0 ≤ coordInt (σ ((d.1.val : ZMod 0), (d.2.val : ZMod 0))).1 ∧
      0 ≤ coordInt (σ (((m * ℓ + d.1.val : ℕ) : ZMod 0), (d.2.val : ZMod 0))).1) :
    IsHalfLocal (fun q => rawTest y α m 0 (q ∘ σ)) := by
  classical
  let s (d : MobOffset ℓ) := σ ((d.1.val : ZMod 0), (d.2.val : ZMod 0))
  let t (d : MobOffset ℓ) := σ (((m * ℓ + d.1.val : ℕ) : ZMod 0), (d.2.val : ZMod 0))
  let A := Finset.univ.image s ∪ Finset.univ.image t
  have hcont : Continuous (fun q => rawTest y α m 0 (q ∘ σ)) :=
    hc.comp (continuous_pi fun _ => continuous_apply _)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨hcont.measurable, ⟨C, ?_⟩, A, ?_, ?_⟩
  · intro q
    simpa [Real.norm_eq_abs] using hC q (Set.mem_univ q)
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hσ d).1
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hσ d).2
  · intro q q' hq
    have hs : (fun d => (q (s d) : Amb n)) = fun d => (q' (s d) : Amb n) := by
      funext d
      exact congrArg Subtype.val (hq (s d) (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ d))))
    have ht : (fun d => (q (t d) : Amb n)) = fun d => (q' (t d) : Amb n) := by
      funext d
      exact congrArg Subtype.val (hq (t d) (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ d))))
    simpa only [rawTest, Nat.zero_add, Function.comp_apply, s, t] using
      congrArg₂ (fun a b => massChord α (y a) (y b)) hs ht

end

end SigmaModel.MassPlaneWitness


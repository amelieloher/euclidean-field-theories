module

public import SigmaModel.Proofs.FieldLimit.DriftPatch.Generator
public import SigmaModel.Proofs.Field.Dual.Conditional
public import SigmaModel.Proofs.Field.Dual.Locality
public import SigmaModel.Proofs.Field.Dual.Transport
public import SigmaModel.Proofs.Bg.Laws.Kernel.Transport
public import SigmaModel.Proofs.Point.Limit.Geometry
import all SigmaModel.Proofs.Bg.Process.Torus.Existence
import all SigmaModel.Proofs.Bg.Laws.Kernel.Transport
import all SigmaModel.Proofs.Point.Limit.Geometry

/-! # The common conditional test (L7906–L7911, L8082). -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FieldDriftPatchAux

open Bg SpinSmoothing TorusProcessExists

noncomputable section

/-- A plane cylinder's rotation score is determined by the four neighbours. -/
@[expose] def planeScore {n : ℕ} (β : ℝ) (x : Site 0 0) (A : Amb n →L[ℝ] Amb n)
    (η : Config (Site 0 0) n) : ℝ :=
  ∑ i : Fin 2, β * (⟪(η x : Amb n) - η (x + step 0 0 i), A (η x)⟫_ℝ +
    ⟪(η x : Amb n) - η (x - step 0 0 i), A (η x)⟫_ℝ)

/-- Common cylinder residual on the plane. Only the sites of Q and their
neighbours enter the source. -/
@[expose] def planeSource {n : ℕ} (β r : ℝ) (Q : Finset (Site 0 0))
    (Y : (E2 → ℝ) → (Q → Amb n) → Amb n) (f : E2 → ℝ)
    (η : Config (Site 0 0) n) : EuclideanSpace ℂ (Fin n) :=
  let v := fun x : Q => (η x : Amb n)
  toC (WithLp.toLp 2 fun i =>
    -pointTime β r * (freeSpinGen (fun u => Y f u i) v -
      ∑ x : Q, ∑ a : RotPlane n, planeScore β x (planeGenerator a) η *
        rotDeriv x (planeGenerator a) (fun u => Y f u i) v) -
      Y (fieldLap f) v i)

theorem neighbours_mem {Q : Finset (Site 0 0)} (x : Q) (i : Fin 2) :
    ((x : Site 0 0) + step 0 0 i ∈ Q ∨
        (x : Site 0 0) + step 0 0 i ∈ exteriorNeighbours Q) ∧
    ((x : Site 0 0) - step 0 0 i ∈ Q ∨
        (x : Site 0 0) - step 0 0 i ∈ exteriorNeighbours Q) := by
  constructor
  · by_cases h : (x : Site 0 0) + step 0 0 i ∈ Q
    · exact Or.inl h
    · exact Or.inr ⟨h, x, x.2, i, Or.inl rfl⟩
  · by_cases h : (x : Site 0 0) - step 0 0 i ∈ Q
    · exact Or.inl h
    · exact Or.inr ⟨h, x, x.2, i, Or.inr (sub_add_cancel ..).symm⟩

theorem planeSource_local {n : ℕ} (β r : ℝ) (Q : Finset (Site 0 0))
    (Y : (E2 → ℝ) → (Q → Amb n) → Amb n) (f : E2 → ℝ)
    (η η' : Config (Site 0 0) n)
    (hη : Set.EqOn η η' ((Q : Set (Site 0 0)) ∪ exteriorNeighbours Q)) :
    planeSource β r Q Y f η = planeSource β r Q Y f η' := by
  have hv : (fun x : Q => (η x : Amb n)) = (fun x : Q => (η' x : Amb n)) :=
    funext fun x => congrArg Subtype.val (hη (Or.inl x.2))
  have hs (x : Q) (a : RotPlane n) :
      planeScore β x (planeGenerator a) η = planeScore β x (planeGenerator a) η' := by
    unfold planeScore
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hη (Or.inl x.2), hη (neighbours_mem x i).1, hη (neighbours_mem x i).2]
  simp only [planeSource, hv, hs]

theorem planeSource_continuous {n : ℕ} (β r : ℝ) (Q : Finset (Site 0 0))
    (Y : (E2 → ℝ) → (Q → Amb n) → Amb n)
    (hY : ∀ f, ContDiff ℝ (⊤ : ℕ∞) (Y f)) (f : E2 → ℝ) :
    Continuous (planeSource β r Q Y f) := by
  have hsc (f : E2 → ℝ) (i : Fin n) :
      ContDiff ℝ (⊤ : ℕ∞) (fun v => Y f v i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hY f) :
      ContDiff ℝ (⊤ : ℕ∞) ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ Y f))
  have hv : Continuous (fun η : Config (Site 0 0) n => fun x : Q => (η x : Amb n)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply (x : Site 0 0))
  have hs (x : Q) (a : RotPlane n) : Continuous (planeScore (n := n) β x (planeGenerator a)) := by
    unfold planeScore
    apply continuous_finsetSum
    intro i _
    fun_prop
  unfold planeSource toC
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp
  apply continuous_pi
  intro i
  apply Complex.continuous_ofReal.comp
  apply Continuous.sub _ ((hsc (fieldLap f) i).continuous.comp hv)
  apply Continuous.const_mul
  apply Continuous.sub
  · unfold freeSpinGen
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun a _ =>
      (TorusProcessExists.rotation_smooth
        (TorusProcessExists.rotation_smooth (hsc f i) x _) x _).continuous.comp hv
  · exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun a _ =>
      (hs x a).mul ((TorusProcessExists.rotation_smooth (hsc f i) x _).continuous.comp hv)

/-- Relabelling the plane cylinder produces the full microscopic generator
on a torus for every configuration agreeing on the cylinder and its collar. -/
theorem planeSource_eq {n R : ℕ} [NeZero R] (β r : ℝ) (Q : Finset (Site 0 0))
    (Y : (E2 → ℝ) → (Q → Amb n) → Amb n)
    (hY : ∀ f, ContDiff ℝ (⊤ : ℕ∞) (Y f)) (f : E2 → ℝ)
    (g : Site 0 0 → Site R R) (e : Q ↪ Site R R) (he : ∀ x : Q, e x = g x)
    (hp : ∀ x i, g (x + step 0 0 i) = g x + step R R i)
    (hm : ∀ x i, g (x - step 0 0 i) = g x - step R R i)
    (η : Config (Site 0 0) n) (q : Config (Site R R) n)
    (hη : ∀ x ∈ (Q : Set (Site 0 0)) ∪ exteriorNeighbours Q, q (g x) = η x) :
    fieldDriftSource β r (torusPotential β R n)
      (fun f v => Y f (patchRestriction e v)) f q = planeSource β r Q Y f η := by
  have hv : patchRestriction e (ambient q) = fun x : Q => (η x : Amb n) := by
    funext x
    change (q (e x) : Amb n) = η x
    rw [he, hη _ (Or.inl x.2)]
  have hsc (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (fun v => Y f v i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hY f) :
      ContDiff ℝ (⊤ : ℕ∞) ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ Y f))
  have hs (x : Q) (a : RotPlane n) :
      rotDeriv (e x) (planeGenerator a) (torusPotential β R n) (ambient q) =
        planeScore β x (planeGenerator a) η := by
    rw [torusPotential_score, planeScore, he]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hp, ← hm]
    simp only [ambient, hη _ (Or.inl x.2), hη _ (neighbours_mem x i).1,
      hη _ (neighbours_mem x i).2]
  unfold fieldDriftSource planeSource
  congr 1
  apply congrArg (WithLp.toLp 2)
  funext i
  rw [show (fun v => Y f (patchRestriction e v) i) =
    (fun v => Y f v i) ∘ patchRestriction e from rfl]
  rw [spinGen_restrict e _ _ (hsc i), hv]
  simp only [freeSpinGen, hs, hv]

/-- A common measurable finite real test on any finite set containing the
cylinder and its exterior layer. -/
theorem planeDual_test {n : ℕ} (hn : 0 < n) (β r : ℝ) (hβ : 0 < β) (hr : 0 < r)
    (Q A : Finset (Site 0 0)) (hA : (Q : Set (Site 0 0)) ∪ exteriorNeighbours Q ⊆ A)
    (Y : (E2 → ℝ) → (Q → Amb n) → Amb n)
    (hY : ∀ f, ContDiff ℝ (⊤ : ℕ∞) (Y f)) (f : E2 → ℝ) :
    ∃ F : Config A n → ℝ, Measurable F ∧
      ∀ η : Config (Site 0 0) n,
        ENNReal.ofReal (F (A.restrict η)) = pointDual β r Q (planeSource β r Q Y f) η ∧
        0 ≤ F (A.restrict η) := by
  have hn' : Nontrivial (Amb n) := by
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  let e : Sph n := Classical.choice (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let η₀ : Config (Site 0 0) n := fun _ => e
  let U := planeSource β r Q Y f
  have hc := planeSource_continuous β r Q Y hY f
  obtain ⟨_, _, hDual⟩ := PointDual.proof n 0 0 hn (Fin n) β r hβ hr Q
  obtain ⟨hmeas, hbound⟩ := hDual U hc.measurable
  let F (q : Config A n) := (pointDual β r Q U (glue A q η₀)).toReal
  refine ⟨F, ENNReal.measurable_toReal.comp (hmeas.comp (continuous_glue A η₀).measurable),
    fun η => ⟨?_, ENNReal.toReal_nonneg⟩⟩
  have agree : Set.EqOn (glue A (A.restrict η) η₀) η (exteriorNeighbours Q) := by
    intro x hx
    have hxA : x ∈ A := hA (Or.inr hx)
    simp [glue, hxA]
  have heq := PointDualLocality.proof n 0 0 (Fin n) β r hβ hr Q U
    (planeSource_local β r Q Y f) _ _ agree
  change ENNReal.ofReal (pointDual β r Q U (glue A (A.restrict η) η₀)).toReal = _
  rw [heq]
  apply ENNReal.ofReal_toReal
  let := isProbabilityMeasure_condLaw hn β Q η
  have hLp : MemLp (fun q => U (glue Q q η)) 2 (condLaw β Q η) :=
    MassAngleMoments.continuous_memLp _ (hc.comp (continuous_glue Q η))
  exact ne_top_of_le_ne_top hLp.eLpNorm_ne_top (hbound η hLp).1

/-- Conditional duals of the plane cylinder and its relabelled torus
cylinder coincide pointwise. -/
theorem planeDual_transport {n R : ℕ} [NeZero R] (β r : ℝ) (hβ : 0 < β) (hr : 0 < r)
    (Q : Finset (Site 0 0)) (g : Site 0 0 → Site R R)
    (hinj : Set.InjOn g ((Q : Set (Site 0 0)) ∪ exteriorNeighbours Q))
    (hp : ∀ x i, g (x + step 0 0 i) = g x + step R R i)
    (hm : ∀ x i, g (x - step 0 0 i) = g x - step R R i)
    (Y : (E2 → ℝ) → (Q → Amb n) → Amb n)
    (hY : ∀ f, ContDiff ℝ (⊤ : ℕ∞) (Y f)) (f : E2 → ℝ)
    (e : Q ↪ Site R R) (he : ∀ x : Q, e x = g x)
    (q : Config (Site R R) n) :
    pointDual β r (Q.image g) (fieldDriftSource β r (torusPotential β R n)
      (fun f v => Y f (patchRestriction e v)) f) q =
      pointDual β r Q (planeSource β r Q Y f) (fun x => q (g x)) := by
  let η : Config (Site 0 0) n := fun x => q (g x)
  let E := PointLimit.imageEquiv Q g (hinj.mono fun _ hx => Or.inl hx)
  have hE (x : Q) : (E x : Site R R) = g x := by
    rfl
  have hη (x : Site 0 0) (_ : x ∈ exteriorNeighbours Q) : q (g x) = η x := rfl
  have hμ := Bg.CondLawTransport.proof n 0 0 R R β Q (Q.image g) g E hE hinj
    (fun i x _ => hp x i) η q hη
  symm
  apply PointDualTransport.proof n 0 0 R R (Fin n) β r hβ hr Q (Q.image g) E η q hμ
  intro w
  symm
  apply planeSource_eq β r Q Y hY f g e he hp hm
  intro x hx
  exact Bg.glue_relabel hE hinj hη w hx

end

end SigmaModel.FieldDriftPatchAux

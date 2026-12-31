module

public import SigmaModel.Statements.Step.RawErrorAssembly
public import SigmaModel.Proofs.Step.RawError.RealJets

/-! Combining the three low-order comparisons on the plane, L2030–L2066, L2081–L2092. -/

public section

namespace SigmaModel.RawError

variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- The nominal terms depend on the real formal coefficients and real energy and polynomial
values. Taking real scalar extensions commutes with their finite gathered sum. -/
private theorem nominal_cast (X : StepData) (D : BulkPart 𝕜 n)
    {e v : Amb n} (h : IsFrame e v) (Y : Lattice) (P : Finset Lattice)
    (E : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    (X.restoration D h).nominal (X.drop n : 𝕜) (X.increment n : 𝕜) Y P E V =
      (((X.restoration (⟨0, 0, 0⟩ : BulkPart ℝ n) h).nominal
        (X.drop n) (X.increment n) Y P E V : ℝ) : 𝕜) := by
  classical
  simp only [Restoration.nominal, Restoration.energyRaw, Restoration.polyRaw,
    Restoration.squareAvg, Restoration.squarePart, Restoration.rootPart,
    Restoration.squareGraph, Restoration.graph, StepData.restoration]
  push_cast
  by_cases hb : P = Periods.plane.ball X.M' Y ∧
      E = Periods.plane.bondsIn (Periods.plane.ball X.M' Y)
  · simp [hb]
  · simp [hb]
    rfl

private theorem nominal_gather_cast (X : StepData) (D : BulkPart 𝕜 n)
    {e v : Amb n} (h : IsFrame e v) (Y : Lattice) (V : Config Lattice n) :
    ((X.restoration D h).nominal (X.drop n : 𝕜) (X.increment n : 𝕜)).gather
      Periods.plane X.M' Y (Periods.plane.ball X.M' Y)
      (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) V =
    ((((X.restoration (⟨0, 0, 0⟩ : BulkPart ℝ n) h).nominal
      (X.drop n) (X.increment n)).gather Periods.plane X.M' Y
      (Periods.plane.ball X.M' Y)
      (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) V : ℝ) : 𝕜) := by
  simp only [TermFamily.gather, Finset.Subset.refl, and_self, ite_true, RCLike.ofReal_sum]
  exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun E _ =>
    nominal_cast X D h Y P E V

private theorem lower_smooth {G : Type} [AddCommGroup G] {T : Periods G}
    {r r' : ℕ} {u A : ℝ} {o : G} {E : Finset (EdgeOf G)} {f : Config G n → 𝕜}
    (h : T.SmoothLe r u o E f A) (hr : r' ≤ r) (hu : 0 ≤ u) :
    T.SmoothLe r' u o E f A :=
  ⟨fun q hq m Z => (h.1 q hq m Z).of_le (by exact_mod_cast hr),
    Tools.jetLe_mono_order h.2 hr hu⟩

private theorem plane_chain (X : StepData) (D : BulkPart 𝕜 n)
    {e v : Amb n} (h : IsFrame e v) (r : ℕ) (hr : r ≤ 8) (hu : 0 ≤ X.u')
    (Y : Lattice) (A : ℝ)
    (hM : Periods.plane.SmoothLe r X.u' Y
      (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) (fun V =>
        ((X.onPlane D).lowOut - (X.onPlane D).smoothSingles).gather
          Periods.plane X.M' Y (Periods.plane.ball X.M' Y)
          (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) V -
        ((∑ j ∈ Finset.range 6, X.eps ^ j *
          ((X.shortIn n).lowCoef j Y).eval (X.legs Y V 0) : ℝ) : 𝕜)) A)
    (hK : Periods.plane.SmoothLe 8 X.u' Y
      (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) (fun V : Config Lattice n =>
        ∑ j ∈ Finset.range 6, X.eps ^ j * ((X.shortIn n).lowCoef j Y).eval (X.legs Y V 0) -
          (X.eps ^ 2 * ((X.formalIn n).second Y).eval (X.legs Y V 0) +
            X.eps ^ 4 * ((X.formalIn n).fourth Y).eval (X.legs Y V 0))) A)
    (hT : Periods.plane.SmoothLe 8 X.u' Y
      (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) (fun V =>
        X.eps ^ 2 * ((X.formalIn n).second Y).eval (X.legs Y V 0) +
        X.eps ^ 4 * ((X.formalIn n).fourth Y).eval (X.legs Y V 0) -
        ((X.restoration (⟨0, 0, 0⟩ : BulkPart ℝ n) h).nominal (X.drop n) (X.increment n)).gather
          Periods.plane X.M' Y (Periods.plane.ball X.M' Y)
          (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) V) A) :
    Periods.plane.SmoothLe r X.u' Y
      (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) (fun V =>
        ((X.onPlane D).lowOut - (X.onPlane D).smoothSingles).gather
          Periods.plane X.M' Y (Periods.plane.ball X.M' Y)
          (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) V -
        ((X.restoration D h).nominal (X.drop n : 𝕜) (X.increment n : 𝕜)).gather
          Periods.plane X.M' Y (Periods.plane.ball X.M' Y)
          (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) V) (A + A + A) := by
  have hKT := hK.sub_chain hT
  have hKT' := hKT.ofReal (𝕜 := 𝕜)
  simp only [RCLike.ofReal_sub] at hKT'
  simp_rw [← nominal_gather_cast X D h] at hKT'
  simpa only [add_assoc] using hM.sub_chain (lower_smooth hKT' hr hu)

/-- The three plane estimates give one common tested ball comparison. -/
theorem planeBounds (hM : LowMoments.Stmt) (hK : LowKernels.Stmt) (hT : ModelTaylor.Stmt)
    (hS : LargeStep.Stmt) (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hc : Cl.IsValid) :
    Uniformly n Cl fun m K X =>
      ∀ (𝕜 : Type) [RCLike 𝕜] (D : BulkPart 𝕜 n) (r : ℕ) (δ κ : ℝ),
        X.Admits r δ κ D true → ∀ (e v : Amb n) (hf : IsFrame e v) (Y : Lattice),
        Periods.plane.SmoothLe r X.u' Y (Periods.plane.bondsIn (Periods.plane.ball X.M' Y))
          (fun V =>
            ((X.onPlane D).lowOut - (X.onPlane D).smoothSingles).gather
              Periods.plane X.M' Y (Periods.plane.ball X.M' Y)
              (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) V -
            ((X.restoration D hf).nominal (X.drop n : 𝕜) (X.increment n : 𝕜)).gather
              Periods.plane X.M' Y (Periods.plane.ball X.M' Y)
              (Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) V)
          (K * X.eps ^ 6 * X.big ^ m) := by
  have hn2 : 2 ≤ n := by omega
  have h₁ := Uniformly.and hn2 (hK n Cl hn hc) (hT n Cl hn hc) ?_ ?_
  rotate_left
  · intro m m' K K' X hX hm hK hKK h Y
    exact ⟨(h Y).1, (h Y).2.1,
      Tools.jetLe_mono (h Y).2.2 (hX.error_le hm (by linarith) hKK (by positivity))⟩
  · intro m m' K K' X hX hm hK hKK h e v hf Y
    exact ⟨(h e v hf Y).1, (h e v hf Y).2.1,
      Tools.jetLe_mono (h e v hf Y).2.2 (hX.error_le hm (by linarith) hKK (by positivity))⟩
  have h₂ := Uniformly.and hn2 (hM n Cl hn hc) h₁ ?_ ?_
  rotate_left
  · intro m m' K K' X hX hm hK hKK h 𝕜 _ D r δ κ hA Y
    obtain ⟨hE, hs, hj⟩ := h 𝕜 D r δ κ hA Y
    exact ⟨hE, hs, Tools.jetLe_mono hj (hX.error_le hm (by linarith) hKK (by positivity))⟩
  · intro m m' K K' X hX hm hK hKK ⟨h₁, h₂⟩
    exact ⟨fun Y => ⟨(h₁ Y).1, (h₁ Y).2.1,
      Tools.jetLe_mono (h₁ Y).2.2 (hX.error_le hm (by linarith) hKK (by positivity))⟩,
      fun e v hf Y => ⟨(h₂ e v hf Y).1, (h₂ e v hf Y).2.1,
        Tools.jetLe_mono (h₂ e v hf Y).2.2
          (hX.error_le hm (by linarith) hKK (by positivity))⟩⟩
  refine h₂.step hS hn id id (fun _ _ => 1) (fun _ K => 3 * K)
    (fun _ K hK => by linarith) ?_
  intro m K X hK hLg ⟨hM, hK', hT⟩ 𝕜 _ D r δ κ hA e v hf Y
  have hu := hLg.ratioU.1.le.trans hLg.ratioU.2.1
  have hr : r ≤ 8 := by rcases hA.order with h | h <;> omega
  have h := plane_chain X D hf r hr hu Y _ (hM 𝕜 D r δ κ hA Y).2
    (hK' Y).2 (hT e v hf Y).2
  convert h using 1
  simp only [id_eq]
  ring

end SigmaModel.RawError

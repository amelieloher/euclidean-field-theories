module

public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
public import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# Extension of the output for CentreChords (L1378–L1403)

Inside a square of coarse sites the given output has small chords. Extend it to the
adjacent comparison windows by clamping each coordinate of a shortest displacement.
-/

@[expose] public section

namespace SigmaModel.CentreChords

open ObsTorus

variable {G : Type} [AddCommGroup G]

theorem mem_plane_ball (x z : Lattice) (r : ℝ) :
    z ∈ planeBall x r ↔ euclNorm (z - x) ≤ r := by
  classical
  simp only [planeBall, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨And.right, fun hz => ⟨⟨?_, ?_⟩, hz⟩⟩
  all_goals
    intro i
    have hc := (coord_abs_le (z - x) i).trans (hz.trans (Nat.le_ceil r))
    simp only [Pi.sub_apply, Int.cast_sub] at hc
    rw [abs_le] at hc
    first
    | change x i - (⌈r⌉₊ : ℤ) ≤ z i
      exact_mod_cast (show (x i : ℝ) - ⌈r⌉₊ ≤ z i by linarith [hc.1])
    | change z i ≤ x i + (⌈r⌉₊ : ℤ)
      exact_mod_cast (show (z i : ℝ) ≤ x i + ⌈r⌉₊ by linarith [hc.2])

theorem mem_wide_singleton (g : StepGrid) (T : Periods G) (M : ℕ) (t : ℝ)
    (o Y : G) : Y ∈ wide g T M t {o} ↔ T.dist o Y ≤ t * M / g.side + 3 := by
  classical
  simp only [wide, Finset.singleton_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_plane_ball] at hz
    exact (dist_le T (z := z - T.lift o) (by simp [T.proj_lift])).trans hz
  · intro h
    obtain ⟨z, hz, he⟩ := exists_shortest T o Y
    refine ⟨T.lift o + z, (mem_plane_ball _ _ _).mpr ?_, ?_⟩
    · simpa [he] using h
    · rw [map_add, T.proj_lift, hz]
      abel

noncomputable def shortOffset (T : Periods G) (o Y : G) : Lattice :=
  (exists_shortest T o Y).choose

theorem shortOffset_proj (T : Periods G) (o Y : G) :
    T.proj (shortOffset T o Y) = Y - o :=
  (exists_shortest T o Y).choose_spec.1

theorem shortOffset_norm (T : Periods G) (o Y : G) :
    euclNorm (shortOffset T o Y) = T.dist o Y :=
  (exists_shortest T o Y).choose_spec.2

theorem shortOffset_eq (T : Periods G) (o Y : G) {R : ℝ} (hT : T.Long (2 * R))
    (z : Lattice) (hz : T.proj z = Y - o) (hr : euclNorm z < R) :
    shortOffset T o Y = z := by
  by_contra hn
  have h := hT (shortOffset T o Y - z) (sub_ne_zero.mpr hn)
    (by rw [map_sub, shortOffset_proj, hz, sub_self])
  have hd := dist_le T hz
  have ht := euclNorm_add_le (shortOffset T o Y) (-z)
  rw [← sub_eq_add_neg, shortOffset_norm, euclNorm_neg] at ht
  linarith

def clamp (a : ℤ) (z : Lattice) : Lattice := fun i => min a (max (-a) (z i))

theorem clamp_abs {a : ℤ} (ha : 0 ≤ a) (z : Lattice) (i : Fin 2) :
    |clamp a z i| ≤ a := by
  unfold clamp
  rw [abs_le]
  constructor <;> omega

theorem clamp_eq {a : ℤ} (z : Lattice) (h : ∀ i, |z i| ≤ a) :
    clamp a z = z := by
  ext i
  have hi := abs_le.mp (h i)
  unfold clamp
  omega

theorem clamp_step {a : ℤ} (ha : 0 ≤ a) (z : Lattice) (i : Fin 2) :
    clamp a (z + unitStep i) = clamp a z ∨
      clamp a (z + unitStep i) = clamp a z + unitStep i := by
  by_cases h : clamp a (z + unitStep i) i = clamp a z i
  · left
    ext j
    by_cases hj : j = i
    · simpa [hj] using h
    · simp [clamp, unitStep, hj]
  · right
    ext j
    by_cases hj : j = i
    · subst j
      simp only [clamp, Pi.add_apply, unitStep, Pi.single_eq_same] at h ⊢
      omega
    · simp [clamp, unitStep, hj]

noncomputable def extendedOutput {n : ℕ} (T : Periods G) (o : G)
    (a : ℤ) (V : Config G n) : Config G n :=
  fun Y => V (o + T.proj (clamp a (shortOffset T o Y)))

theorem extended_agrees {n : ℕ} (T : Periods G) (o : G) {a : ℤ} (V : Config G n)
    (Y : G) (hY : T.dist o Y ≤ a) : extendedOutput T o a V Y = V Y := by
  have h : ∀ i, |shortOffset T o Y i| ≤ a := by
    intro i
    have hi := (coord_abs_le (shortOffset T o Y) i).trans (shortOffset_norm T o Y ▸ hY)
    exact_mod_cast hi
  unfold extendedOutput
  rw [clamp_eq _ h, shortOffset_proj]
  congr 1
  abel

private theorem axis_bound {E : Type} [SeminormedAddCommGroup E] (F : ℤ → E) (m : ℤ) (t : ℝ)
    (h : ∀ i, min 0 m ≤ i → i < max 0 m → ‖F i - F (i + 1)‖ ≤ t) :
    ‖F 0 - F m‖ ≤ (m.natAbs : ℝ) * t := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hold := ih (fun i h0 h1 => h i (by omega) (by omega))
    have hnew := h (k : ℤ) (by omega) (by omega)
    have he : ((↑k + 1 : ℤ).natAbs : ℝ) = ((k : ℤ).natAbs : ℝ) + 1 := by
      have : (↑k + 1 : ℤ).natAbs = (k : ℤ).natAbs + 1 := by omega
      exact_mod_cast this
    rw [he, add_mul, one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F k) _).trans (add_le_add hold hnew)
  | pred k ih =>
    have hold := ih (fun i h0 h1 => h i (by omega) (by omega))
    have he' : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
    have hnew := h (-(k : ℤ) - 1) (by omega) (by omega)
    rw [he', norm_sub_rev] at hnew
    have he : ((-↑k - 1 : ℤ).natAbs : ℝ) = ((-(k : ℤ)).natAbs : ℝ) + 1 := by
      have : (-↑k - 1 : ℤ).natAbs = (-(k : ℤ)).natAbs + 1 := by omega
      exact_mod_cast this
    rw [he, add_mul, one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F (-↑k)) _).trans (add_le_add hold hnew)

theorem rectangle_walk {E : Type} [SeminormedAddCommGroup E]
    (F : Lattice → E) (a b : Lattice) (t : ℝ)
    (h : ∀ z i, (∀ j, |(z - a) j| ≤ |(b - a) j|) → ‖F z - F (z + unitStep i)‖ ≤ t) :
    ‖F a - F b‖ ≤ (stepNorm (b - a) : ℝ) * t := by
  let d := b - a
  let F₀ (k : ℤ) := F (a + ![k, 0])
  let F₁ (k : ℤ) := F (a + ![d 0, k])
  have walk (i : Fin 2) (v : ℤ → Lattice)
      (hv : ∀ k, v (k + 1) = v k + unitStep i)
      (hb : ∀ k, min 0 (d i) ≤ k → k < max 0 (d i) → ∀ j, |v k j| ≤ |d j|) :
      ‖F (a + v 0) - F (a + v (d i))‖ ≤ ((d i).natAbs : ℝ) * t := by
    refine axis_bound (fun k => F (a + v k)) (d i) t ?_
    intro k h₀ h₁
    rw [hv, ← add_assoc]
    exact h _ _ (by simpa [d] using hb k h₀ h₁)
  have hw₀ : ‖F₀ 0 - F₀ (d 0)‖ ≤ ((d 0).natAbs : ℝ) * t := by
    refine walk 0 (fun k => ![k, 0]) ?_ ?_
    · intro k
      ext j
      fin_cases j <;> simp [unitStep]
    · intro k hk hl j
      fin_cases j
      · change |k| ≤ |d 0|
        rw [abs_le]
        by_cases hd : 0 ≤ d 0
        · rw [abs_of_nonneg hd]; constructor <;> omega
        · rw [abs_of_nonpos (by omega : d 0 ≤ 0)]; constructor <;> omega
      · exact abs_nonneg _
  have hw₁ : ‖F₁ 0 - F₁ (d 1)‖ ≤ ((d 1).natAbs : ℝ) * t := by
    refine walk 1 (fun k => ![d 0, k]) ?_ ?_
    · intro k
      ext j
      fin_cases j <;> simp [unitStep]
    · intro k hk hl j
      fin_cases j
      · rfl
      · change |k| ≤ |d 1|
        rw [abs_le]
        by_cases hd : 0 ≤ d 1
        · rw [abs_of_nonneg hd]; constructor <;> omega
        · rw [abs_of_nonpos (by omega : d 1 ≤ 0)]; constructor <;> omega
  have he₀ : a + ![(0 : ℤ), 0] = a := by ext j; fin_cases j <;> simp
  have he₁ : a + ![d 0, d 1] = b := by
    ext j
    fin_cases j <;> simp [d]
  change ‖F a - F b‖ ≤ (stepNorm d : ℝ) * t
  rw [stepNorm, Nat.cast_add, add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F₁ 0) _).trans
    (add_le_add (by simpa only [F₀, F₁, he₀] using hw₀)
      (by simpa only [F₁, he₁] using hw₁))

theorem extended_step {n : ℕ} (T : Periods G) (o : G) {a : ℤ} (ha : 0 ≤ a)
    (V : Config G n) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z i, (∀ j, |z j| ≤ a) → (∀ j, |(z + unitStep i) j| ≤ a) →
      ‖T.diff V (o + T.proj z, i)‖ ≤ b) (z : Lattice) (i : Fin 2) :
    ‖(V (o + T.proj (clamp a (z + unitStep i))) : Amb n) -
      V (o + T.proj (clamp a z))‖ ≤ b := by
  rcases clamp_step ha z i with he | he
  · rw [he, sub_self, norm_zero]
    exact hb
  · have h' := h (clamp a z) i (clamp_abs ha _) (he ▸ clamp_abs ha (z + unitStep i))
    rw [he, map_add, ← add_assoc]
    exact h'

theorem extended_anchor_bound {n : ℕ} (T : Periods G) (o : G) {a : ℤ} (ha : 0 ≤ a)
    (V : Config G n) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z i, (∀ j, |z j| ≤ a) → (∀ j, |(z + unitStep i) j| ≤ a) →
      ‖T.diff V (o + T.proj z, i)‖ ≤ b) (Y : G) :
    ‖(extendedOutput T o a V Y : Amb n) - V o‖ ≤
      (stepNorm (shortOffset T o Y) : ℝ) * b := by
  let F := fun z : Lattice => (V (o + T.proj (clamp a z)) : Amb n)
  have he : clamp a 0 = 0 := clamp_eq _ (by simpa using ha)
  have hf := rectangle_walk F 0 (shortOffset T o Y) b fun z i _ => by
    rw [norm_sub_rev]
    exact extended_step T o ha V hb h z i
  simpa [F, extendedOutput, he, map_zero, add_zero, sub_zero, norm_sub_rev] using hf

theorem extended_good_step {n : ℕ} (T : Periods G) (o : G) {a : ℤ} (ha : 0 ≤ a)
    (V : Config G n) {b R : ℝ} (hb : 0 < b) (hT : T.Long (2 * R))
    (h : ∀ z i, (∀ j, |z j| ≤ a) → (∀ j, |(z + unitStep i) j| ≤ a) →
      ‖T.diff V (o + T.proj z, i)‖ < b) (e : EdgeOf G)
    (he : T.dist o e.1 + 1 < R) :
    ‖T.diff (extendedOutput T o a V) e‖ < b := by
  let z := shortOffset T o e.1
  have hz : T.proj z = e.1 - o := shortOffset_proj T o e.1
  have htip : T.proj (z + unitStep e.2) = T.tip e - o := by
    rw [map_add, hz, Periods.tip, Periods.step]
    abel
  have hn : euclNorm (z + unitStep e.2) < R := by
    have ht := euclNorm_add_le z (unitStep e.2)
    rw [show euclNorm z = T.dist o e.1 from shortOffset_norm .., ObsEnergy.unit_length] at ht
    linarith
  have htip' := shortOffset_eq T o (T.tip e) hT _ htip hn
  change ‖(extendedOutput T o a V (T.tip e) : Amb n) - extendedOutput T o a V e.1‖ < b
  unfold extendedOutput
  rw [htip']
  rcases clamp_step ha z e.2 with he | he
  · rw [he, sub_self, norm_zero]
    exact hb
  · have h' := h (clamp a z) e.2 (clamp_abs ha _) (he ▸ clamp_abs ha (z + unitStep e.2))
    rw [he, map_add, ← add_assoc]
    exact h'

end SigmaModel.CentreChords


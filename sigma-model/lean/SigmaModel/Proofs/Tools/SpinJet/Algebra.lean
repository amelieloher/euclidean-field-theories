module

public import SigmaModel.Defs.Exp.Regular
public import SigmaModel.Proofs.Obs.Jets.RotationDerivOfSpinJet

/-! Basic calculus of output-spin jets (L1336, L1538).
Use these lemmas for constants, linear combinations, monotonicity and evaluation of JetAt.
The arguments are adapted from Exp/SquareNormal/Jets and Exp/LocalTerms/Jacobian.
-/

public section

namespace SigmaModel.Tools

open Filter Set ObsJets
open scoped Topology

/-- Enlarge a jet bound. -/
theorem jetAt_mono {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u B C : ℝ} {f : Config G n → W} {V : Config G n}
    (hf : JetAt r u f V B) (h : B ≤ C) : JetAt r u f V C :=
  ⟨hf.1, fun m hm A hA => (hf.2 m hm A hA).trans h⟩

/-- A constant has jet bound equal to its norm. -/
theorem jetAt_const {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u : ℝ} {V : Config G n} (c : W) :
    JetAt r u (fun _ => c) V ‖c‖ := by
  refine ⟨fun _ _ => contDiffAt_const, ?_⟩
  intro m hm A hA
  refine ((iteratedFDeriv ℝ m (fun _ : Fin m → ℝ => c) 0).le_opNorm _).trans ?_
  have hp : (∏ i : Fin m, ‖(Pi.single i (1 : ℝ) : Fin m → ℝ)‖) ≤ 1 := by
    calc
      _ ≤ ∏ _i : Fin m, (1 : ℝ) := by
        gcongr with i
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
          by_cases h : k = i <;> simp [h]
      _ = 1 := by simp
  refine (mul_le_of_le_one_right (norm_nonneg _) hp).trans ?_
  cases m with
  | zero => simp
  | succ m => simp [iteratedFDeriv_succ_const]

/-- Add two jet bounds. -/
theorem jetAt_add {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u B D : ℝ}
    {f g : Config G n → W} {V : Config G n}
    (hf : JetAt r u f V B) (hg : JetAt r u g V D) :
    JetAt r u (fun v => f v + g v) V (B + D) := by
  refine ⟨fun m A => (hf.1 m A).add (hg.1 m A), ?_⟩
  intro m hm A hA
  let F := fun z : Fin m → ℝ => f (rotateSpins A z V)
  let H := fun z : Fin m → ℝ => g (rotateSpins A z V)
  change ‖iteratedFDeriv ℝ m (F + H) 0 _‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hf.1 m A).of_le (by exact_mod_cast hm))
    ((hg.1 m A).of_le (by exact_mod_cast hm)), add_apply]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 m hm A hA) (hg.2 m hm A hA))

/-- Scale a jet bound by the absolute scalar. -/
theorem jetAt_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u B : ℝ} {f : Config G n → W} {V : Config G n}
    (hf : JetAt r u f V B) (a : ℝ) :
    JetAt r u (fun v => a • f v) V (|a| * B) := by
  refine ⟨fun m A => (hf.1 m A).const_smul a, ?_⟩
  intro m hm A hA
  let F := fun z : Fin m → ℝ => f (rotateSpins A z V)
  change ‖iteratedFDeriv ℝ m (a • F) 0 _‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((hf.1 m A).of_le (by exact_mod_cast hm)),
    smul_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 m hm A hA) (abs_nonneg _)

/-- Bound the jet of a difference. -/
theorem jetAt_sub {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u B C : ℝ} {f g : Config G n → W} {V : Config G n}
    (hf : JetAt r u f V B) (hg : JetAt r u g V C) :
    JetAt r u (fun v => f v - g v) V (B + C) := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul, sub_eq_add_neg] using
    jetAt_add hf (jetAt_smul hg (-1))

/-- Sum finitely many jet bounds. -/
theorem jetAt_sum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u : ℝ} {V : Config G n} {ι : Type}
    (S : Finset ι) (f : ι → Config G n → W) (B : ι → ℝ)
    (h : ∀ i ∈ S, JetAt r u (f i) V (B i)) :
    JetAt r u (fun v => ∑ i ∈ S, f i v) V (∑ i ∈ S, B i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (jetAt_const (G := G) (r := r) (u := u) (V := V) (0 : W))
  | insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using
      jetAt_add (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The order-zero jet controls the value. -/
theorem jetAt_value {G : Type} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n r : ℕ} {u B : ℝ} {f : Config G n → W} {V : Config G n}
    (h : JetAt r u f V B) : ‖f V‖ ≤ B := by
  have h' := h.2 0 (Nat.zero_le _) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  rw [iteratedFDeriv_zero_apply] at h'
  have he : rotateSpins (fun j : Fin 0 => Fin.elim0 j) (0 : Fin 0 → ℝ) V = V := by
    funext x
    apply Subtype.ext
    simp [ObsJets.rotateSpins_ambient]
  have hz : (![] : Fin 0 → ℝ) = 0 := Subsingleton.elim _ _
  simpa only [hz, he] using h'

/-- A finite linear combination with bounded absolute weight preserves a uniform jet bound. -/
theorem jetAt_weighted_sum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u B C : ℝ} {V : Config G n} {ι : Type}
    (S : Finset ι) (a : ι → ℝ) (f : ι → Config G n → W) (hB : 0 ≤ B)
    (ha : ∑ i ∈ S, |a i| ≤ C)
    (h : ∀ i ∈ S, a i ≠ 0 → JetAt r u (f i) V B) :
    JetAt r u (fun v => ∑ i ∈ S, a i • f i v) V (C * B) := by
  classical
  apply jetAt_mono (B := ∑ i ∈ S, |a i| * B)
  · apply jetAt_sum
    intro i hi
    by_cases hz : a i = 0
    · simpa [hz] using (jetAt_const (G := G) (n := n) (r := r) (u := u) (V := V) (0 : W))
    · exact jetAt_smul (h i hi hz) (a i)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ha hB

/-- Decrease the order and the size of the allowed rotation directions. -/
theorem jetAt_restrict {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r s : ℕ} {u w B : ℝ} {f : Config G n → W} {V : Config G n}
    (hf : JetAt r u f V B) (hs : s ≤ r) (hw : w ≤ u) :
    JetAt s w f V B := by
  refine ⟨fun m A => (hf.1 m A).of_le (by exact_mod_cast hs), ?_⟩
  intro m hm A hA
  exact hf.2 m (hm.trans hs) A fun i x v =>
    (hA i x v).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))

/-- Every jet bound is nonnegative, by evaluation at order zero. -/
theorem jetAt_nonneg {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u B : ℝ} {f : Config G n → W} {V : Config G n}
    (hf : JetAt r u f V B) : 0 ≤ B :=
  (norm_nonneg (f V)).trans (jetAt_value hf)

/-- A continuous linear map preserves jets with its operator norm as a factor. -/
theorem jetAt_map {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u B : ℝ} {f : Config G n → E} {V : Config G n}
    (hf : JetAt r u f V B) (L : E →L[ℝ] W) :
    JetAt r u (fun v => L (f v)) V (‖L‖ * B) := by
  refine ⟨fun m A => L.contDiff.contDiffAt.comp 0 (hf.1 m A), ?_⟩
  intro m hm A hA
  let F := fun z : Fin m → ℝ => f (rotateSpins A z V)
  change ‖iteratedFDeriv ℝ m (L ∘ F) 0 _‖ ≤ _
  rw [L.iteratedFDeriv_comp_left (hf.1 m A) (by exact_mod_cast hm)]
  change ‖L (iteratedFDeriv ℝ m F 0 _)‖ ≤ _
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf.2 m hm A hA) (norm_nonneg _))

end SigmaModel.Tools

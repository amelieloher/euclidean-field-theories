module

public import SigmaModel.Proofs.Exp.SquareNormal.Contraction
public import SigmaModel.Proofs.Obs.Jets.RotationDerivOfSpinJet
import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds

/-!
# Rotation jets for SquareErrorNormal (L1363–L1374)

The unit-spin identity makes the normal part of a relative spin a quadratic jet.
-/

public section

namespace SigmaModel.SquareNormal

open Filter Set ObsJets NormedSpace
open scoped Topology

theorem jet_mono {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u B C : ℝ} {f : Config G n → W} {V : Config G n}
    (hf : JetAt r u f V B) (h : B ≤ C) : JetAt r u f V C :=
  ⟨hf.1, fun m hm A hA => (hf.2 m hm A hA).trans h⟩

theorem jet_const {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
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

theorem jet_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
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

theorem jet_sub {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u B C : ℝ} {f g : Config G n → W} {V : Config G n}
    (hf : JetAt r u f V B) (hg : JetAt r u g V C) :
    JetAt r u (fun v => f v - g v) V (B + C) := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul, sub_eq_add_neg] using
    jet_add hf (jet_smul hg (-1))

theorem jet_sum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u : ℝ} {V : Config G n} {ι : Type}
    (S : Finset ι) (f : ι → Config G n → W) (B : ι → ℝ)
    (h : ∀ i ∈ S, JetAt r u (f i) V (B i)) :
    JetAt r u (fun v => ∑ i ∈ S, f i v) V (∑ i ∈ S, B i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (jet_const (G := G) (r := r) (u := u) (V := V) (0 : W))
  | insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using
      jet_add (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem jet_nhds_congr {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u B : ℝ} {f g : Config G n → W} {V : Config G n}
    (hf : JetAt r u f V B)
    (h : ∀ (m : ℕ) (A : Fin m → G → Skew n),
      (fun z => f (rotateSpins A z V)) =ᶠ[𝓝 0] fun z => g (rotateSpins A z V)) :
    JetAt r u g V B := by
  refine ⟨fun m A => (hf.1 m A).congr_of_eventuallyEq (h m A).symm, ?_⟩
  intro m hm A hA
  rw [← (Filter.EventuallyEq.iteratedFDeriv ℝ (h m A) m).eq_of_nhds]
  exact hf.2 m hm A hA

private theorem generator_bound {n m : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (A : Fin m → Skew n) (hA : ∀ i, ‖matrixEnd n (A i)‖ ≤ u) :
    ‖parameterGenerator A 1‖ ≤ m * u := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [parameterGenerator_apply]
  simp only [mul_one]
  calc
    _ ≤ ∑ i, ‖z i • matrixEnd n (A i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, ‖z‖ * u := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm z i) (hA i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

private theorem exp_eval_smooth {n : ℕ} (v : Amb n) (r : ℕ) :
    ContDiff ℝ r (fun A : SpinEnd n => exp A v) := by
  have he : ContDiff ℝ r (exp : SpinEnd n → SpinEnd n) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact (ContinuousLinearMap.apply ℝ (Amb n) v).contDiff.comp he

private theorem exp_eval_deriv_bound {n j : ℕ} (v : Sph n) :
    ‖iteratedFDeriv ℝ j (fun A : SpinEnd n => exp A v) 0‖ ≤
      ‖iteratedFDeriv ℝ j (exp : SpinEnd n → SpinEnd n) 0‖ := by
  let L := ContinuousLinearMap.apply ℝ (Amb n) (v : Amb n)
  have he : ContDiffAt ℝ j (exp : SpinEnd n → SpinEnd n) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (0 : SpinEnd n)).contDiffAt
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro A
    rw [one_mul]
    simpa [L] using A.le_opNorm (v : Amb n)
  exact (L.norm_iteratedFDeriv_comp_left he le_rfl).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL)

private theorem rotate_eval {G : Type} {n m : ℕ} (A : Fin m → G → Skew n)
    (x : G) (V : Config G n) :
    (fun z => (rotateSpins A z V x : Amb n)) =
      (fun R : SpinEnd n => exp R (V x)) ∘ parameterGenerator (fun i => A i x) 1 := by
  funext z
  rw [rotateSpins_ambient]
  simp [parameterGenerator_apply]

theorem rotation_spin_smooth {G : Type} {n r m : ℕ} (A : Fin m → G → Skew n)
    (V : Config G n) (x : G) :
    ContDiff ℝ r (fun z => (rotateSpins A z V x : Amb n)) := by
  rw [rotate_eval A x V]
  exact (exp_eval_smooth (V x) r).comp (parameterGenerator (fun i => A i x) 1).contDiff

private theorem rotation_spin_positive_order {G : Type} {n m : ℕ} {u : ℝ}
    (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hm : 0 < m) (hm₈ : m ≤ 8)
    (A : Fin m → G → Skew n)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * ‖v‖) (V : Config G n) (x : G) :
    ‖iteratedFDeriv ℝ m (fun z => (rotateSpins A z V x : Amb n)) 0‖ ≤
      (8 : ℝ) ^ 8 * ‖iteratedFDeriv ℝ m (exp : SpinEnd n → SpinEnd n) 0‖ * u := by
  let L := parameterGenerator (fun i => A i x) 1
  have hL : ‖L‖ ≤ m * u := by
    apply generator_bound hu
    intro i
    apply ContinuousLinearMap.opNorm_le_bound _ hu
    intro v
    rw [matrixEnd_apply]
    exact hA i x v
  rw [rotate_eval A x V]
  have hs := (exp_eval_smooth (V x) m).contDiffAt (x := L 0)
  refine (Bg.ChartEstimates.normLinearCompAt L hs).trans ?_
  rw [map_zero]
  have hpow : ‖L‖ ^ m ≤ 8 ^ 8 * u := by
    calc
      _ ≤ ((m : ℝ) * u) ^ m := by gcongr
      _ = (m : ℝ) ^ m * u ^ m := mul_pow _ _ _
      _ ≤ _ := by
        have h₁ : (m : ℝ) ^ m ≤ 8 ^ 8 :=
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm₈) _).trans
            (pow_le_pow_right₀ (by norm_num) hm₈)
        have h₂ : u ^ m ≤ u := by
          simpa using pow_le_pow_of_le_one hu hu₁ (show 1 ≤ m by omega)
        exact mul_le_mul h₁ h₂ (pow_nonneg hu _) (by positivity)
  calc
    _ ≤ ‖iteratedFDeriv ℝ m (exp : SpinEnd n → SpinEnd n) 0‖ * (8 ^ 8 * u) :=
      mul_le_mul (exp_eval_deriv_bound (V x)) hpow (by positivity) (by positivity)
    _ = _ := by ring

/-- The jet of a relative spin is bounded by its chord and the size of the directions. -/
theorem relative_spin_bound (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Type) (V : Config G n) (x : G) (a : Amb n)
      (u B : ℝ), 0 ≤ u → u ≤ 1 → u ≤ B → ‖(V x : Amb n) - a‖ ≤ B →
      JetAt 8 u (fun v => (v x : Amb n) - a) V (C * B) := by
  classical
  let C : ℝ := 1 + 8 ^ 8 * ∑ j ∈ Finset.range 9,
    ‖iteratedFDeriv ℝ j (exp : SpinEnd n → SpinEnd n) 0‖
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hC, ?_⟩
  intro G V x a u B hu hu₁ huB ha
  refine ⟨fun m A => ((rotation_spin_smooth (r := 8) A V x).sub
    contDiff_const).contDiffAt, ?_⟩
  intro m hm A hA
  let f := fun z : Fin m → ℝ => (rotateSpins A z V x : Amb n)
  have hB : 0 ≤ B := hu.trans huB
  by_cases hz : m = 0
  · subst m
    have h0 : f 0 = V x := by simp [f, rotateSpins_ambient]
    change ‖iteratedFDeriv ℝ 0 (fun z => f z - a) 0 _‖ ≤ _
    rw [iteratedFDeriv_zero_apply, h0]
    exact ha.trans (le_mul_of_one_le_left hB hC)
  · have hsm : ContDiffAt ℝ m f 0 := (rotation_spin_smooth A V x).contDiffAt
    have hc : (fun z : Fin m → ℝ => f z - a) = f - fun _ => a := rfl
    rw [hc, iteratedFDeriv_sub_apply hsm contDiffAt_const,
      show iteratedFDeriv ℝ m (fun _ : Fin m → ℝ => a) 0 = 0 by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
        simp [iteratedFDeriv_succ_const], sub_zero]
    have hprod : (∏ i : Fin m, ‖(Pi.single i (1 : ℝ) : Fin m → ℝ)‖) ≤ 1 := by
      calc
        _ ≤ ∏ _i : Fin m, (1 : ℝ) := by
          gcongr with i
          exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
            by_cases h : k = i <;> simp [h]
        _ = 1 := by simp
    refine ((iteratedFDeriv ℝ m f 0).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hprod).trans ?_)
    have h := rotation_spin_positive_order hu hu₁ (Nat.pos_of_ne_zero hz) hm A hA V x
    have hs : ‖iteratedFDeriv ℝ m (exp : SpinEnd n → SpinEnd n) 0‖ ≤
        ∑ j ∈ Finset.range 9, ‖iteratedFDeriv ℝ j (exp : SpinEnd n → SpinEnd n) 0‖ :=
      Finset.single_le_sum
        (f := fun j => ‖iteratedFDeriv ℝ j (exp : SpinEnd n → SpinEnd n) 0‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    refine h.trans ?_
    calc
      _ ≤ (8 : ℝ) ^ 8 * (∑ j ∈ Finset.range 9,
          ‖iteratedFDeriv ℝ j (exp : SpinEnd n → SpinEnd n) 0‖) * B := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hB

theorem unit_normal_identity {n : ℕ} (e v : Sph n) :
    inner ℝ (e : Amb n) ((v : Amb n) - e) =
      (-1 / 2 : ℝ) * inner ℝ ((v : Amb n) - e) ((v : Amb n) - e) := by
  have he : inner ℝ (e : Amb n) (e : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]; simp
  have hv : inner ℝ (v : Amb n) (v : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]; simp
  rw [inner_sub_right, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm (v : Amb n) (e : Amb n), he, hv]
  ring

/-- A unit spin with a first-order relative jet has a quadratic normal component. -/
theorem unit_normal_bound {G : Type} {n r : ℕ} {u B : ℝ} {V : Config G n}
    {f : Config G n → Sph n} (e : Sph n) (hB : 0 ≤ B)
    (h : JetAt r u (fun v => (f v : Amb n) - e) V B) :
    JetAt r u (fun v => inner ℝ (e : Amb n) ((f v : Amb n) - e)) V
      ((2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2) * B ^ 2) := by
  have h₁ := jet_bilinear (innerSL ℝ (E := Amb n)) (norm_innerSL_le ℝ) hB hB h h
  have h₂ := jet_smul h₁ (-1 / 2)
  apply jet_mono (B := (|(-1 / 2 : ℝ)| * (2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * B * B)))
  · change JetAt r u (fun v => (-1 / 2 : ℝ) *
      inner ℝ ((f v : Amb n) - e) ((f v : Amb n) - e)) V _ at h₂
    simpa only [← unit_normal_identity] using h₂
  · rw [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have hn : 0 ≤ (2 : ℝ) ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * B ^ 2 := by positivity
    nlinarith

/-- A finite linear combination with bounded absolute weight preserves a uniform jet bound. -/
theorem jet_weighted_sum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u B C : ℝ} {V : Config G n} {ι : Type}
    (S : Finset ι) (a : ι → ℝ) (f : ι → Config G n → W) (hB : 0 ≤ B)
    (ha : ∑ i ∈ S, |a i| ≤ C)
    (h : ∀ i ∈ S, a i ≠ 0 → JetAt r u (f i) V B) :
    JetAt r u (fun v => ∑ i ∈ S, a i • f i v) V (C * B) := by
  classical
  apply jet_mono (B := ∑ i ∈ S, |a i| * B)
  · apply jet_sum
    intro i hi
    by_cases hz : a i = 0
    · simpa [hz] using (jet_const (G := G) (n := n) (r := r) (u := u) (V := V) (0 : W))
    · exact jet_smul (h i hi hz) (a i)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ha hB

theorem jet_inner_const {G : Type} {n r : ℕ} {u B : ℝ}
    {V : Config G n} {f : Config G n → Amb n} (e : Sph n)
    (hf : JetAt r u f V B) (hB : 0 ≤ B) :
    JetAt r u (fun v => inner ℝ (e : Amb n) (f v)) V B := by
  let L := innerSL ℝ (e : Amb n)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    simpa [L] using norm_inner_le_norm (𝕜 := ℝ) (e : Amb n) w
  refine ⟨fun m A => L.contDiff.contDiffAt.comp 0 (hf.1 m A), ?_⟩
  intro m hm A hA
  let F := fun z : Fin m → ℝ => f (rotateSpins A z V)
  change ‖iteratedFDeriv ℝ m (L ∘ F) 0 _‖ ≤ B
  rw [L.iteratedFDeriv_comp_left (hf.1 m A) (by exact_mod_cast hm)]
  change ‖L (iteratedFDeriv ℝ m F 0 _)‖ ≤ B
  exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hf.2 m hm A hA)
    (norm_nonneg _)).trans (mul_le_of_le_one_left hB hL))

theorem fixed_normal_bound {G : Type} {n r : ℕ} {u B : ℝ} {V : Config G n}
    (e q : Sph n) (hB : 0 ≤ B) (hq : ‖(q : Amb n) - e‖ ≤ B) :
    JetAt r u (fun _ => inner ℝ (e : Amb n) ((q : Amb n) - e)) V (B ^ 2) := by
  apply jet_mono (jet_const _)
  rw [unit_normal_identity, real_inner_self_eq_norm_sq, norm_mul,
    show ‖(-1 / 2 : ℝ)‖ = 1 / 2 by norm_num [Real.norm_eq_abs],
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hp : ‖(q : Amb n) - e‖ ^ 2 ≤ B ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hB).2 hq
  nlinarith [sq_nonneg B]

private theorem normal_tang_identity {n : ℕ} (e T q : Sph n) :
    inner ℝ (e : Amb n) (tang (T : Amb n) (q : Amb n)) =
      inner ℝ (e : Amb n) ((q : Amb n) - e) -
      inner ℝ (e : Amb n) ((T : Amb n) - e) +
      (1 / 2 : ℝ) * inner ℝ ((q : Amb n) - T) ((q : Amb n) - T) *
        inner ℝ (e : Amb n) (T : Amb n) := by
  have hT : inner ℝ (T : Amb n) (T : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]; simp
  have hq : inner ℝ (q : Amb n) (q : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]; simp
  simp only [tang, inner_sub_right, inner_sub_left, inner_smul_right]
  rw [real_inner_comm (q : Amb n) (T : Amb n), hT, hq]
  ring

/-- Uniform normal estimates for the moving parent and for its tangent coordinate. -/
theorem normal_spin_bounds (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Type) (V : Config G n) (x : G) (e q : Sph n)
      (u B : ℝ), 0 ≤ u → u ≤ 1 → u ≤ B →
      ‖(V x : Amb n) - e‖ ≤ B → ‖(q : Amb n) - e‖ ≤ B →
      JetAt 8 u (fun v => inner ℝ (e : Amb n) ((v x : Amb n) - e)) V (C * B ^ 2) ∧
      JetAt 8 u (fun v => inner ℝ (e : Amb n) (tang (v x : Amb n) q)) V (C * B ^ 2) := by
  obtain ⟨D, hD, hspin⟩ := relative_spin_bound n
  let K : ℝ := 2 ^ (8 : ℕ) * ((((8 : ℕ) : ℝ) + 1) ^ (8 : ℕ)) ^ 2
  have hK : 1 ≤ K := by norm_num [K]
  let C := 1 + K * D ^ 2 + K ^ 2 * (1 + D) ^ 2 * D
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hC₁ : K * D ^ 2 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ K ^ 2 * (1 + D) ^ 2 * D by positivity]
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ K * D ^ 2 by positivity,
      show 0 ≤ K ^ 2 * (1 + D) ^ 2 * D by positivity]
  refine ⟨C, hC, ?_⟩
  intro G V x e q u B hu hu₁ huB hV hq
  have hB := hu.trans huB
  have hv := hspin G V x e u B hu hu₁ huB hV
  have hn := unit_normal_bound e (show 0 ≤ D * B by positivity) hv
  have hn' : JetAt 8 u (fun v => inner ℝ (e : Amb n) ((v x : Amb n) - e)) V
      (K * D ^ 2 * B ^ 2) := by
    convert hn using 1
    dsimp [K]
    ring
  refine ⟨jet_mono hn' (mul_le_mul_of_nonneg_right hC₁ (sq_nonneg B)), ?_⟩
  have hq' := jet_mono (jet_const (G := G) (n := n) (r := 8) (u := u) (V := V)
      ((q : Amb n) - e)) hq
  have hrel := jet_sub hq' hv
  have hrel' : JetAt 8 u (fun v => (q : Amb n) - (v x : Amb n)) V ((1 + D) * B) := by
    convert hrel using 1
    · funext v; abel
    · ring
  have hsq := jet_bilinear (innerSL ℝ (E := Amb n)) (norm_innerSL_le ℝ)
    (show 0 ≤ (1 + D) * B by positivity) (show 0 ≤ (1 + D) * B by positivity) hrel' hrel'
  have hv₀ := hspin G V x 0 u 1 hu hu₁ hu₁ (by simp)
  have hv₁ : JetAt 8 u (fun v => (v x : Amb n)) V D := by simpa using hv₀
  have hdot := jet_inner_const e hv₁ hD₀
  have hp := jet_bilinear (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
    (show 0 ≤ K * ((1 + D) * B) * ((1 + D) * B) by positivity) hD₀ hsq hdot
  have hp' : JetAt 8 u (fun v => (1 / 2 : ℝ) *
      inner ℝ ((q : Amb n) - (v x : Amb n)) ((q : Amb n) - (v x : Amb n)) *
        inner ℝ (e : Amb n) (v x)) V
      (K ^ 2 * (1 + D) ^ 2 * D * B ^ 2) := by
    have h := jet_smul hp (1 / 2)
    apply jet_mono
    · convert h using 1
      funext v
      change _ = (1 / 2 : ℝ) *
        (inner ℝ ((q : Amb n) - (v x : Amb n)) ((q : Amb n) - (v x : Amb n)) *
          inner ℝ (e : Amb n) (v x))
      ring
    · rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      change (1 / 2 : ℝ) * (K * (K * ((1 + D) * B) * ((1 + D) * B)) * D) ≤ _
      have hnn : 0 ≤ K ^ 2 * (1 + D) ^ 2 * D * B ^ 2 := by positivity
      calc
        _ = (1 / 2 : ℝ) * (K ^ 2 * (1 + D) ^ 2 * D * B ^ 2) := by ring
        _ ≤ _ := mul_le_of_le_one_left hnn (by norm_num)
  have hsum := jet_add (jet_sub (fixed_normal_bound e q hB hq) hn') hp'
  have hfinal : (fun v : Config G n => inner ℝ (e : Amb n) (tang (v x : Amb n) q)) =
      fun v => inner ℝ (e : Amb n) ((q : Amb n) - e) -
        inner ℝ (e : Amb n) ((v x : Amb n) - e) +
        (1 / 2 : ℝ) * inner ℝ ((q : Amb n) - (v x : Amb n)) ((q : Amb n) - (v x : Amb n)) *
          inner ℝ (e : Amb n) (v x) := funext fun v => normal_tang_identity e (v x) q
  rw [hfinal]
  convert hsum using 1
  dsimp [C]
  ring

end SigmaModel.SquareNormal


module

public import SigmaModel.Proofs.Lift.InverseError.ParamRegular
public import SigmaModel.Proofs.Tools.AngleGrowth.Iteration

/-!
# Parameter-dependent finite scalar series
L3944–L3948, L3965–L3981. Use the finite perturbation expansion in the
parameter and input coordinates together, retaining regularity on the closed strip.
-/

public section

namespace SigmaModel.LiftInverseError

open Bg LiftFlatScore Tools Set MeasureTheory ProbabilityTheory Finset

noncomputable section

/-- Joint two-jet growth in the interior and C¹ regularity on the closed strip for both
the iterated scalar contractions and their finite angle sum. -/
theorem param_series_growth (B : ℝ) (D M d a J : ℕ) (hB : 1 ≤ B) :
    ∃ K : ℝ, ∃ e : ℕ, 0 < K ∧ ∀ {I E : Type*} [Fintype I] [DecidableEq I]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (s F η Q : ℝ) (S : Set E) (P : E → Matrix I I ℝ) (m : E → I → ℝ)
      (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ))
      (W : E × (I → ℝ) → I → ℝ) (f : E × (I → ℝ) → ℝ),
      1 ≤ s → 0 ≤ F → 0 ≤ η → η ≤ 1 → IsClosed S → Convex ℝ S →
      (interior S).Nonempty → (∀ w ∈ S, ‖w‖ ≤ Q) →
      (Fintype.card I : ℝ) ≤ B * s ^ D →
      (∀ w ∈ S, (stdGaussian (EuclideanSpace ℝ I)).map (R w) = gaussianCoords 0 (P w)) →
      ContDiffOn ℝ 1 m S → ContDiffOn ℝ 1 R S →
      (∀ w ∈ interior S, JetAt 2 m w (B * s ^ M)) →
      (∀ w ∈ interior S, JetAt 2 R w (B * s ^ M)) →
      (∀ i, ContDiffOn ℝ 1 (fun y => W y i) (S ×ˢ Set.univ)) →
      ContDiffOn ℝ 1 f (S ×ˢ Set.univ) →
      (∀ i w, w ∈ interior S → ∀ z, JetAt 2 (fun y => W y i) (w, z) (η * s ^ d)) →
      (∀ w ∈ interior S, ∀ z, JetAt 2 f (w, z) (F * (1 + ‖z‖) ^ a)) →
      let G := fun g (p : E × (I → ℝ)) i =>
        gaussianG0 (P p.1) (m p.1) (fun z => g (p.1, z)) p.2 i
      let T := fun g p => -(∑ i, W p i * G g p i)
      let U := fun p i => ∑ k ∈ range (J + 1), G (T^[k] f) p i
      ContDiffOn ℝ 1 (T^[J + 1] f) (S ×ˢ Set.univ) ∧
      (∀ i, ContDiffOn ℝ 1 (fun p => U p i) (S ×ˢ Set.univ)) ∧
      ∀ p : E × (I → ℝ), p.1 ∈ interior S →
        JetAt 2 (T^[J + 1] f) p (K * F * s ^ e * (1 + ‖p.2‖) ^ a) ∧
        ∀ i, JetAt 2 (fun y => U y i) p (K * F * s ^ e * (1 + ‖p.2‖) ^ a) := by
  have hterm (k : ℕ) := gaussianG0_param_contract_iterate_growth B D M 2 a d 0 k hB
  choose K e hK hk using hterm
  obtain ⟨L, hL, hG⟩ := gaussianG0_param_growth B D M 2 a hB
  let t := (M + D) * (a + 2 + 1)
  let n := (range (J + 2)).sup e + t
  let C := K (J + 1) + ∑ k ∈ range (J + 1), L * K k
  have hC : 0 < C := by
    dsimp [C]
    exact add_pos_of_pos_of_nonneg (hK _) (sum_nonneg fun k _ => mul_nonneg hL.le (hK k).le)
  refine ⟨C, n, hC, ?_⟩
  intro I E _ _ _ _ _ s F η Q S P m R W f hs hF hη hη1 hS hSc hSne hQ hcard hLaw
    hm hR hmj hRj hW hf hWj hfj G T U
  have hbase (k : ℕ) (p : E × (I → ℝ)) (hp : p.1 ∈ interior S) :
      JetAt 2 (T^[k] f) p (K k * F * η ^ k * s ^ e k * (1 + ‖p.2‖) ^ a) := by
    have h := hk k s F η (interior S) P m R W f hs hF hη isOpen_interior hcard
      (fun w hw => hLaw w (interior_subset hw)) hmj hRj (by simpa using hWj) hfj p hp
    change JetAt 2 (T^[k] f) p _ at h
    simpa only [Nat.mul_zero, Nat.add_zero] using h
  have hg (k : ℕ) (p : E × (I → ℝ)) (hp : p.1 ∈ interior S) (i : I) :
      JetAt 2 (fun y => G (T^[k] f) y i) p
        (L * K k * F * η ^ k * s ^ (e k + t) * (1 + ‖p.2‖) ^ a) := by
    have hKk := hK k
    have h := hG s (K k * F * η ^ k * s ^ e k) (interior S) P m R (T^[k] f)
      hs (by positivity) isOpen_interior hcard (fun w hw => hLaw w (interior_subset hw))
      hmj hRj (fun w hw z => hbase k (w, z) hw) i p hp
    refine h.mono ?_
    simp only [t, pow_add]
    ring_nf
    exact le_rfl
  have hT (k : ℕ) : ContDiffOn ℝ 1 (T^[k] f) (S ×ˢ Set.univ) := by
    induction k with
    | zero => exact hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hreg (i : I) : ContDiffOn ℝ 1 (fun p => G (T^[k] f) p i) (S ×ˢ Set.univ) := by
        have hKk := hK k
        exact angle_contDiffOn_closed S hS hSc hSne Q (B * s ^ M)
          (K k * F * η ^ k * s ^ e k) (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hs))
          (by positivity) hQ a P m R (T^[k] f) hLaw hm hR
          (fun w hw => ⟨(hmj w hw).smooth.of_le (by norm_num),
            fun j hj => (hmj w hw).norm_le j (by omega)⟩)
          (fun w hw => ⟨(hRj w hw).smooth.of_le (by norm_num),
            fun j hj => (hRj w hw).norm_le j (by omega)⟩) ih
          (fun w hw z => ⟨(hbase k (w, z) hw).smooth.of_le (by norm_num),
            fun j hj => (hbase k (w, z) hw).norm_le j (by omega)⟩) i
      exact (ContDiffOn.sum (fun i _ => (hW i).mul (hreg i))).neg
  have hreg (k : ℕ) (i : I) :
      ContDiffOn ℝ 1 (fun p => G (T^[k] f) p i) (S ×ˢ Set.univ) := by
    have hKk := hK k
    exact angle_contDiffOn_closed S hS hSc hSne Q (B * s ^ M)
      (K k * F * η ^ k * s ^ e k) (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hs))
      (by positivity) hQ a P m R (T^[k] f) hLaw hm hR
      (fun w hw => ⟨(hmj w hw).smooth.of_le (by norm_num),
        fun j hj => (hmj w hw).norm_le j (by omega)⟩)
      (fun w hw => ⟨(hRj w hw).smooth.of_le (by norm_num),
        fun j hj => (hRj w hw).norm_le j (by omega)⟩) (hT k)
      (fun w hw z => ⟨(hbase k (w, z) hw).smooth.of_le (by norm_num),
        fun j hj => (hbase k (w, z) hw).norm_le j (by omega)⟩) i
  refine ⟨hT (J + 1), fun i => ContDiffOn.sum (fun k _ => hreg k i), ?_⟩
  intro p hp
  have hKJ := hK (J + 1)
  have hsum : 0 ≤ ∑ k ∈ range (J + 1), L * K k :=
    sum_nonneg fun k _ => mul_nonneg hL.le (hK k).le
  have he (k : ℕ) (hk : k < J + 2) : e k + t ≤ n :=
    Nat.add_le_add_right (le_sup (mem_range.mpr hk)) _
  have hηk (k : ℕ) : η ^ k ≤ 1 := pow_le_one₀ hη hη1
  refine ⟨(hbase (J + 1) p hp).mono ?_, fun i => ?_⟩
  · have hCJ : K (J + 1) ≤ C := by dsimp [C]; linarith
    have hen : e (J + 1) ≤ n := (Nat.le_add_right _ _).trans (he _ (by omega))
    calc
      _ ≤ C * F * 1 * s ^ n * (1 + ‖p.2‖) ^ a := by gcongr; exact hηk _
      _ = _ := by ring
  · have hterm (k : ℕ) (hk : k ∈ range (J + 1)) := (hg k p hp i).mono
      (show _ ≤ L * K k * F * s ^ n * (1 + ‖p.2‖) ^ a by
        have hKk := hK k
        have hen := he k (by have := mem_range.mp hk; omega)
        calc
          _ ≤ L * K k * F * 1 * s ^ n * (1 + ‖p.2‖) ^ a := by gcongr; exact hηk _
          _ = _ := by ring)
    refine (JetAt.sum (range (J + 1)) hterm).mono ?_
    simp only [← sum_mul]
    have hsumC : ∑ k ∈ range (J + 1), L * K k ≤ C := by dsimp [C]; linarith
    gcongr

end

end SigmaModel.LiftInverseError

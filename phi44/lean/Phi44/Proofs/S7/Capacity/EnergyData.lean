module

public import Phi44.Proofs.S7.Capacity.EnergyLower
public import Phi44.Proofs.S7.Capacity.ExtensionEstimates
import Phi44.Proofs.S7.Capacity.OscillationCost
public import Phi44.Statements.S7.ReferenceInequalities
import Phi44.Proofs.S7.Capacity.Matrix
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Ref.TorusDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The hypotheses of the localized energy comparison

Paper lines 1102–1126. The path estimate and the block mean
bound control the weighted costs uniformly in the fine side.
-/

open Filter Matrix Finset

namespace Phi44.Proofs

/-- At scale `b`, a sufficiently small coefficient is bounded by an
arbitrary prescribed inverse power of the block side. -/
public theorem capacity_eventually_le_scaled {s A : ℝ} (hs : 0 < s) {k : ℕ} (hk : k ≠ 0) :
    ∀ᶠ b : ℕ in atTop, A ≤ s * (b : ℝ) ^ k := by
  obtain ⟨n, hn⟩ := exists_nat_ge (A / s)
  filter_upwards [eventually_ge_atTop (max 1 n)] with b hb
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (le_max_left 1 n).trans hb
  have hbn := hn.trans (Nat.cast_le.mpr ((le_max_right 1 n).trans hb))
  exact ((div_le_iff₀ hs).mp hbn).trans
    ((mul_comm (b : ℝ) s).le.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hb₁ hk) hs.le))

/-- The screened matrix is symmetric. -/
public theorem capacity_screened_symm (N b : ℕ) [NeZero N] :
    (-laplacian N + ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)).IsSymm := by
  have hlap : (laplacian N).IsSymm := by
    ext x y
    simp only [transpose_apply, laplacian, Matrix.of_apply, eq_comm (a := y) (b := x)]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    have h₁ : x = y + unitSite k ↔ y = x - unitSite k := by
      rw [eq_sub_iff_add_eq, eq_comm]
    have h₂ : x = y - unitSite k ↔ y = x + unitSite k := by
      rw [eq_sub_iff_add_eq, eq_comm]
    simp only [h₁, h₂, add_comm]
  exact hlap.neg.add (Matrix.isSymm_one.smul _)

/-- The weighted Laplacian is symmetric by its two-point kernel. -/
public theorem capacity_weighted_symm {N : ℕ} [NeZero N] (r : ℝ) (w : TorusField N) :
    (weightedLaplacian r w).IsSymm := by
  ext x y
  simp only [transpose_apply, weightedLaplacian, Matrix.of_apply, coercive_dist_comm y x, add_comm (w y)]
  by_cases h : x = y
  · subst y
    simp only [add_comm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- The lower energy comparison with a uniform constant, after choosing
the allowed errors at the fine block scale. -/
public theorem capacity_extension_energy_lower_of (hSq : CompletingSquare.Stmt)
    (hT : GaussianReference.planeWave.Stmt) (hΔ : BoundsAtEveryField.deltaw.Stmt)
    (hSob : GaussianReference.inequalities.Stmt) {a K M : ℝ}
    (ha : 0 < a) (hK : 0 < K) (hM : 0 < M) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ 1 / 2 ∧
    ∀ r > (0 : ℝ), ∀ γ > (0 : ℝ), ∀ A ≥ (0 : ℝ), ∀ᶠ (b : ℕ) in atTop,
    ∀ (N : ℕ) [NeZero b] [NeZero N], Odd b → 2 * a / (b : ℝ) ≤ r / 16 →
    ∀ (δ Λ ϱ : ℝ) (D : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (w : TorusField (b * N)),
    D.IsSymm → IsWeight w → CurvatureBounds γ δ Λ ϱ D w → CapacityAttained b ϱ δ D w →
    let P := D - δ • weightedLaplacian ϱ w
    let W := capacityWeight b ϱ δ D w
    let Q := -laplacian (b * N) + ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (∀ x y, |P x y| ≤ A * env r w ![x, y]) →
    (∀ y, 0 ≤ W y) →
    (∀ y, ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), w x ≤ M * W y) →
    ∀ (h : TorusField N) (f : TorusField (b * N)),
    (∀ y x, torusDist x (scaleSite b y) ≤ 3 * b + 1 →
      |h y - (b : ℝ) * f x| ≤ K * (capacityOscillation a h y + η * |h y|)) →
    (∀ y x k, torusDist x (scaleSite b y) ≤ 3 * b + 1 →
      |(b : ℝ) * f (x + unitSite k) - (b : ℝ) * f x| ≤ K * capacityOscillation a h y / b) →
    ∀ u : TorusField (b * N),
      ∑ y, W y * h y ^ 2 ≤
        C * (capacityTrialEnergy Q P f u + ∑ y, W y * capacityOscillation a h y ^ 2) := by
  obtain ⟨C, η, hC, hη, hη', hcompare⟩ := capacity_energy_lower_of hSq ha hK
  refine ⟨C, η, hC, hη, hη', ?_⟩
  intro r hr γ hγ A hA
  obtain ⟨B₁, hB₁, B₂, hB₂, hlower⟩ := hcompare r hr
  obtain ⟨R, hR, hcost⟩ := capacity_compensated_R_cost_of hΔ (half_pos hr) γ hγ
  obtain ⟨D₀, hD₀, hcut⟩ := capacity_minimizer_cost_of hT hΔ (half_pos hr) ha γ hγ M hM
  obtain ⟨P₀, hP₀, hpath⟩ := capacity_P_from_block_gradient_of hT (half_pos hr) ha
  let G := P₀ * K ^ 2 * M
  refine (capacity_eventually_le_scaled (s := 1) (A := A * B₂ * D₀) one_pos (by decide : 2 ≠ 0)).and
    (capacity_eventually_le_scaled (s := 1) (A := B₁ * A * R * max 1 G) one_pos (by decide : 2 ≠ 0)) |>.mono ?_
  intro b ⟨hs₁, hs₂⟩ N _ _ hb hbr δ Λ ϱ D w hD hw hCurv hAtt P W Q hPe hW hmean h f hv hg u
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hP : FormLE 0 P := by
    intro v
    rw [zero_mulVec, dotProduct_zero]
    exact (mul_nonneg hγ.le (sum_nonneg fun x _ => mul_nonneg (hw x).1 (sq_nonneg _))).trans
      (capacity_compensated_form_lower hCurv v)
  have hPs : P.IsSymm := hD.sub ((capacity_weighted_symm ϱ w).smul _)
  have hQ : Q.PosDef := by
    apply capacity_posDef_of_screened hSob (NeZero.pos b) (Nat.le_mul_of_pos_right _ (NeZero.pos _))
      one_pos (capacity_screened_symm _ _)
    rw [one_smul]
    exact fun _ => le_rfl
  have hcap := fun y => capacity_cutoff_minEnergy_of hSq ϱ δ D w hAtt y hQ hPs hP
  have hg' (x : TorusSite (b * N)) (k : Fin 4) :
      |f (x + unitSite k) - f x| ≤ (K / (b : ℝ) ^ 2) * capacityOscillation a h (capacityBlockIndex hT hb x) := by
    let y := capacityBlockIndex hT hb x
    have hh := hg y x k (by linarith only [coercive_block_radius y x (capacityBlockIndex_mem hT hb x), hb₀])
    rw [← mul_sub, abs_mul, abs_of_pos hb₀] at hh
    exact ((le_div_iff₀' hb₀).mpr hh).trans_eq (by ring)
  have hs : ∀ y, (∑ x ∈ univ.filter (inBlock b y), w x) ≤ (b : ℝ) ^ 4 * (M * W y) := by
    intro y
    have hh := hmean y
    rw [inv_mul_eq_div] at hh
    exact ((div_le_iff₀ (pow_pos hb₀ 4)).mp hh).trans_eq (mul_comm _ _)
  let O := ∑ y, W y * capacityOscillation a h y ^ 2
  have hPC : capacityP (r / 2) w f ≤ G * O := by
    have hd : a / (b : ℝ) ≤ (r / 2) / 8 := by linarith only [hbr, div_nonneg ha.le hb₀.le,
      show 2 * a / (b : ℝ) = 2 * (a / (b : ℝ)) by ring]
    refine (hpath b N hb hd w f h (fun x => (hw x).1) (K / (b : ℝ) ^ 2) (by positivity) hg').trans ?_
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (hs y) (sq_nonneg _)) (by positivity)).trans_eq ?_
    dsimp only [G, O]
    simp only [mul_sum]
    exact sum_congr rfl fun y _ => by field_simp [hb₀.ne']
  have hu : B₁ * A * ((b : ℝ) ^ 2)⁻¹ * capacityR (r / 2) w u ≤ capacityTrialEnergy Q P f u + O := by
    let E := capacityTrialEnergy Q P f u
    have hE : 0 ≤ E := add_nonneg (by simpa only [zero_mulVec, dotProduct_zero] using hP u)
      (coercive_energy_nonneg b (u - f))
    have hO : 0 ≤ O := sum_nonneg fun y _ => mul_nonneg (hW y) (sq_nonneg _)
    have hRG := (hcost (b * N) b δ Λ ϱ w u f D hw hCurv).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hPC E) hR.le)
    have hs : B₁ * A * ((b : ℝ) ^ 2)⁻¹ * R * max 1 G ≤ 1 := by
      rw [show B₁ * A * ((b : ℝ) ^ 2)⁻¹ * R * max 1 G =
        (B₁ * A * R * max 1 G) / (b : ℝ) ^ 2 by ring, div_le_one (pow_pos hb₀ 2)]
      simpa only [one_mul] using hs₂
    have hmax : E + G * O ≤ max 1 G * (E + O) := by
      rw [mul_add]
      exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 G) hE)
        (mul_le_mul_of_nonneg_right (le_max_right 1 G) hO)
    calc
      _ ≤ (B₁ * A * ((b : ℝ) ^ 2)⁻¹) * (R * (E + G * O)) :=
        mul_le_mul_of_nonneg_left hRG (by positivity)
      _ = (B₁ * A * ((b : ℝ) ^ 2)⁻¹ * R) * (E + G * O) := by ring
      _ ≤ (B₁ * A * ((b : ℝ) ^ 2)⁻¹ * R) * (max 1 G * (E + O)) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
      _ ≤ _ := (le_of_eq (by ring)).trans (mul_le_of_le_one_left (add_nonneg hE hO) hs)
  refine hlower b N P w (fun x => (hw x).1) hPs hP A hA hPe hQ W h f hW hv ?_ hcap ?_ u hu
  · intro y x k hx
    refine (hg y x k hx).trans ?_
    apply div_le_div_of_nonneg_right _ hb₀.le
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hK.le
  · have hbr' : 2 * a / (b : ℝ) ≤ (r / 2) / 8 := hbr.trans_eq (by ring)
    obtain ⟨U, hU⟩ := hcut b N hb hbr' δ Λ ϱ D w hw hCurv hAtt hmean hW
    refine ⟨U, fun y => ⟨(hU y).1, ?_⟩⟩
    have he : 0 ≤ env (2 * a) W ![y] := sum_nonneg fun z _ => mul_nonneg (hW z) (Real.exp_pos _).le
    have hA' : A * B₂ * ((b : ℝ) ^ 2)⁻¹ * D₀ ≤ 1 := by
      rw [show A * B₂ * ((b : ℝ) ^ 2)⁻¹ * D₀ =
        (A * B₂ * D₀) / (b : ℝ) ^ 2 by ring, div_le_one (pow_pos hb₀ 2)]
      simpa only [one_mul] using hs₁
    exact (mul_le_mul_of_nonneg_left (hU y).2 (by positivity)).trans
      ((le_of_eq (by ring)).trans (mul_le_of_le_one_left (by positivity) hA'))

end Phi44.Proofs

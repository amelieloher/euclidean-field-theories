module

public import SigmaModel.Proofs.Screen.SlowEnergy.SmallBounds

/-!
# ScreenSmallEnergy

The estimate e.scr.small at L5835–L5848. The degree-two source at L5844 is
paired by adjunction with the squared cutoff of the rotation. This gives
the bound for every β > 0 in the fixed statement.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

open FormCalc Bg ScreenEnergy

private theorem small_absorb {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}
    (w φ : ι → ℝ) (V G : FormSp ℝ ν 1) :
    let Y := (minPair (extGraph ℝ ν w 1) V).fst
    let E := ∑ x, φ x ^ 2 * labelCost w V x
    E ≤ ‖cutOne φ V‖ ^ 2 + ⟪cutOne φ Y, cutOne φ G⟫_ℝ + 4 * (3 / 100 : ℝ) ^ 2 * E →
    E ≤ 4 * (‖cutOne φ V‖ ^ 2 + ‖cutOne φ G‖ ^ 2) := by
  let Y := (minPair (extGraph ℝ ν w 1) V).fst
  let E := ∑ x, φ x ^ 2 * labelCost w V x
  change (E ≤ ‖cutOne φ V‖ ^ 2 + ⟪cutOne φ Y, cutOne φ G⟫_ℝ + 4 * (3 / 100 : ℝ) ^ 2 * E) →
    E ≤ 4 * (‖cutOne φ V‖ ^ 2 + ‖cutOne φ G‖ ^ 2)
  intro h
  have hy : ‖cutOne φ Y‖ ^ 2 ≤ E := by
    rw [cutOne_norm_sq]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    unfold labelCost
    exact le_add_of_nonneg_right (siteEnergy_nonneg _ _)
  have he : 0 ≤ E := (sq_nonneg _).trans hy
  have hi : ⟪cutOne φ Y, cutOne φ G⟫_ℝ ≤ ‖cutOne φ Y‖ * ‖cutOne φ G‖ :=
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm _ _)
  have hc := sq_nonneg (‖cutOne φ Y‖ - ‖cutOne φ G‖)
  nlinarith only [h, hi, hc, he, hy, sq_nonneg ‖cutOne φ V‖, sq_nonneg ‖cutOne φ G‖]

/-- Small-label energy bound from localisation and rotation divergence. -/
theorem ScreenSmallEnergy.proof_of (hloc : Bg.LocalisationPair.Stmt)
    (hscore : FormCalc.RotationDivergence.Stmt) : ScreenSmallEnergy.Stmt := by
  intro n hn
  let B := 1 + ∑ a : Fin n × Fin n, ‖rotationMap (planeGen a.1 a.2)‖
  have hB₀ : 0 < B := by
    have h : 0 ≤ ∑ a : Fin n × Fin n, ‖rotationMap (planeGen a.1 a.2)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [B]
    linarith
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨400000 * (n : ℝ) * B ^ 2, by positivity, ?_⟩
  intro ι _ _ β c g K P s data hcg hb hP a _
  let D := Finset.univ.filter fun x => s x < 1
  let f := indicatorProfile D
  let ν := scoreLaw β c g K
  let w := fun x => s x / √β
  let A := planeGen a.1 a.2
  let φ := fun x => s x * (1 + s x)
  have hA : A.transpose = -A := planeGen_skew _ _
  have hB : ‖rotationMap A‖ ≤ B := by
    have h : ‖rotationMap A‖ ≤ ∑ a : Fin n × Fin n, ‖rotationMap (planeGen a.1 a.2)‖ :=
      Finset.single_le_sum (f := fun a : Fin n × Fin n => ‖rotationMap (planeGen a.1 a.2)‖)
        (fun b _ => norm_nonneg _) (Finset.mem_univ a)
    dsimp [B]
    linarith
  have hU := (pairPotential_contDiff β c g).add data.weight_smooth
  let : IsFiniteMeasure ν := Codifferential.finite_expLaw hU.continuous
  have hw (x : ι) : w x ≠ 0 :=
    (div_pos (data.speed_pos x) (Real.sqrt_pos.mpr data.beta_pos)).ne'
  have hDP (x : ι) (hx : x ∈ P) : x ∈ D := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (hP x hx).1⟩
  have hfP (x : ι) (hx : x ∈ P) (y : ι) (hy : y ∈ P) : f x = f y := by
    simp [f, indicatorProfile, hDP x hx, hDP y hy]
  let R := rotationForm (fun x => f x / w x) A
  let S : SmoothFun ι n := ⟨rotScore (𝕜 := ℝ) β c g f A, rotScore_contDiff β c g f A⟩
  let Z := scoreForm S
  let G := cls ν (Z.ext w)
  let V := cls ν R.val
  have hV : screenRotation ν β s D A = V := screenRotation_eq D data.beta_pos s A hA
  obtain ⟨hgraph, htest⟩ := rotation_graph_cut (ν := ν) φ (fun x => f x / w x) w A hA
  have hSZ := ((SmoothFormClass.proof ℝ ι n 0 Z w).2.2 ν).2.2
  have hVS := (hscore ℝ ι n β c g K P f w A data.bond_symm data.weight_smooth
    data.weight_local data.weight_rot hfP hw hA).2.2
  change GraphAdjoint (extGraph ℝ ν w 0) (cls ν (rotArr (fun x => f x / w x) (fun _ => A)))
    (funCls ν (fun q => rotScore (𝕜 := ℝ) β c g f A (ambient q))) at hVS
  have hVS' : GraphAdjoint (extGraph ℝ ν w 0) V (cls ν Z.val) := by
    change GraphAdjoint (extGraph ℝ ν w 0) (cls ν R.val) (cls ν (scoreForm S).val)
    rw [show R.val = _ from rotationForm_val _ A hA, scoreForm_val]
    exact hVS
  have hφP (x : ι) (hx : x ∈ P) (y : ι) (hy : y ∈ P) : φ x = φ y :=
    congrArg (fun z => z * (1 + z)) ((hP x hx).2 y hy).symm
  have hφ (x : ι) : 0 ≤ (3 / 100 : ℝ) * φ x := by dsimp [φ]; positivity [data.speed_pos x]
  have he := pair_localisation hloc (by omega : 2 ≤ n) data (fun x => (hcg x).1)
    φ φ (3 / 100) hφP hφ
    (fun x y h => small_cutoff_diff (data.speed_pos x).le (data.speed_pos y).le (hb x y h))
    V G (cls ν (R.ext w)) (cls ν Z.val) hVS' hSZ hgraph htest
  have he' := small_absorb w φ V G he
  have hR := small_rotation_norm (ν := ν) data.beta_pos s data.speed_pos D
    (fun x hx => (Finset.mem_filter.mp hx).2) A hA B hB
  rw [hV] at hR
  have hG := small_gradient_norm (ν := ν) data.beta_pos s data.speed_pos c g
    data.bond_symm data.bond_nonneg (fun x => (hcg x).1) (fun x => (hcg x).2) hb A hA B hB
  change ‖cutOne φ G‖ ^ 2 ≤ 82944 * (n : ℝ) * B ^ 2 * β * D.card * (ν Set.univ).toReal at hG
  change (∑ x, φ x ^ 2 * labelCost w (screenRotation ν β s D A) x) ≤
    400000 * (n : ℝ) * B ^ 2 * β * D.card * (ν Set.univ).toReal
  rw [hV]
  refine he'.trans ((mul_le_mul_of_nonneg_left (add_le_add hR hG) (by norm_num)).trans ?_)
  have hnon : 0 ≤ (n : ℝ) * B ^ 2 * β * D.card * (ν Set.univ).toReal := by
    positivity [data.beta_pos]
  nlinarith only [hnon]

end SigmaModel



module

public import SigmaModel.Proofs.Prob.Path.Filling
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Continuous endpoint correction for the measurable choice in P2:L4596–4602, L6209. -/

public section

open scoped NNReal

namespace SigmaModel.ProbPath

noncomputable section

variable {K a b n : ℕ} {L : ℝ≥0} {r r' : Config (ProbRect a b) n}

private def raw (P : ReferencePath (K := K) L r r') (q q' : Config (ProbRect a b) n)
    (t : ℝ) (x : ProbRect a b) : Amb n :=
  (P.path t x : Amb n) + (1-t) • ((q x : Amb n)-(r x : Amb n)) +
    t • ((q' x : Amb n)-(r' x : Amb n))

private def clampTime (t : ℝ) : ℝ := min 1 (max 0 t)

private theorem clamp_mem (t : ℝ) : clampTime t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

private theorem clamp_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clampTime t = t := by
  rw [clampTime, max_eq_right ht.1, min_eq_right ht.2]

/-- Correct both endpoints of a reference path by affine ambient increments and normalize. -/
def ReferencePath.corrected (P : ReferencePath (K := K) L r r') (p : Sph n)
    (z : (Config (ProbRect a b) n × Config (ProbRect a b) n) × ℝ) :
    Config (ProbRect a b) n :=
  fun x => unitize p (raw P z.1.1 z.1.2 (clampTime z.2) x)

theorem ReferencePath.corrected_measurable (P : ReferencePath (K := K) L r r') (p : Sph n) :
    Measurable (P.corrected p) := by
  apply Measurable.of_eval
  intro x
  apply (measurable_unitize p).comp
  have hc : Continuous clampTime := continuous_const.min (continuous_const.max continuous_id)
  have ht : Continuous (fun t => P.path (clampTime t) x) :=
    (P.time x).continuousOn.comp_continuous hc clamp_mem
  have hP : Continuous (fun t => (P.path (clampTime t) x : Amb n)) :=
    continuous_subtype_val.comp ht
  let X := (Config (ProbRect a b) n × Config (ProbRect a b) n) × ℝ
  have hm : Measurable (fun z : X => (P.path (clampTime z.2) x : Amb n)) :=
    hP.measurable.comp measurable_snd
  have hs : Measurable (fun z : X => clampTime z.2) := hc.measurable.comp measurable_snd
  have hq : Measurable (fun z : X => (z.1.1 x : Amb n)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply x).comp
      (measurable_fst.comp measurable_fst))
  have hq' : Measurable (fun z : X => (z.1.2 x : Amb n)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply x).comp
      (measurable_snd.comp measurable_fst))
  exact (hm.add ((measurable_const.sub hs).smul (hq.sub measurable_const))).add
    (hs.smul (hq'.sub measurable_const))

private theorem close_coordinates {q q' : Config (ProbRect a b) n} {δ : ℝ}
    (h : dist (q,q') (r,r') < δ) (x : ProbRect a b) :
    ‖(q x : Amb n)-(r x : Amb n)‖ ≤ δ ∧ ‖(q' x : Amb n)-(r' x : Amb n)‖ ≤ δ := by
  rw [Prod.dist_eq] at h
  constructor
  · exact (dist_le_pi_dist q r x).trans ((le_max_left _ _).trans h.le)
  · exact (dist_le_pi_dist q' r' x).trans ((le_max_right _ _).trans h.le)

private theorem raw_close (P : ReferencePath (K := K) L r r')
    {q q' : Config (ProbRect a b) n} {δ : ℝ} (h : dist (q,q') (r,r') < δ)
    (x : ProbRect a b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (raw P q q' t x) (P.path t x : Amb n) ≤ δ := by
  rw [dist_eq_norm]
  have he : raw P q q' t x - (P.path t x : Amb n) =
      (1-t) • ((q x : Amb n)-(r x : Amb n)) +
      t • ((q' x : Amb n)-(r' x : Amb n)) := by
    unfold raw
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg (sub_nonneg.mpr ht.2), norm_smul_of_nonneg ht.1]
  have hh := close_coordinates h x
  calc
    _ ≤ (1-t)*δ + t*δ := add_le_add
      (mul_le_mul_of_nonneg_left hh.1 (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hh.2 ht.1)
    _ = _ := by ring

private theorem raw_time (P : ReferencePath (K := K) L r r')
    {q q' : Config (ProbRect a b) n} {δ : ℝ} (h : dist (q,q') (r,r') < δ)
    (x : ProbRect a b) {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    dist (raw P q q' t x) (raw P q q' s x) ≤ ((L : ℝ)+2*δ)*dist t s := by
  rw [dist_eq_norm]
  have he : raw P q q' t x - raw P q q' s x =
      ((P.path t x : Amb n)-(P.path s x : Amb n)) +
        (s-t) • ((q x : Amb n)-(r x : Amb n)) +
        (t-s) • ((q' x : Amb n)-(r' x : Amb n)) := by
    unfold raw
    simp only [sub_smul, one_smul]
    abel
  rw [he]
  have hP := (P.time x).dist_le_mul t ht s hs
  change dist (P.path t x : Amb n) (P.path s x : Amb n) ≤ _ at hP
  rw [dist_eq_norm] at hP
  have hh := close_coordinates h x
  calc
    _ ≤ ‖(P.path t x : Amb n)-(P.path s x : Amb n)‖ +
        ‖(s-t) • ((q x : Amb n)-(r x : Amb n))‖ +
        ‖(t-s) • ((q' x : Amb n)-(r' x : Amb n))‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (L : ℝ)*dist t s + dist t s*δ + dist t s*δ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm s t,
        Real.dist_eq]
      exact add_le_add (add_le_add hP (mul_le_mul_of_nonneg_left hh.1 (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hh.2 (abs_nonneg _))
    _ = _ := by ring

private theorem raw_lower (P : ReferencePath (K := K) L r r')
    {q q' : Config (ProbRect a b) n} (hK : 4 ≤ K) (h : dist (q,q') (r,r') < 1/(K : ℝ))
    (x : ProbRect a b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1/2 : ℝ) ≤ ‖raw P q q' t x‖ := by
  have hk : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hδ : 1/(K : ℝ) ≤ 1/4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk
  have hc := (raw_close P h x ht).trans hδ
  have hh := norm_sub_le (raw P q q' t x) (raw P q q' t x - (P.path t x : Amb n))
  rw [sub_sub_cancel, norm_eq_of_mem_sphere] at hh
  rw [dist_eq_norm] at hc
  linarith

private theorem corrected_dist (P : ReferencePath (K := K) L r r') (p : Sph n)
    {q q' : Config (ProbRect a b) n} (hK : 4 ≤ K) (h : dist (q,q') (r,r') < 1/(K : ℝ))
    (x y : ProbRect a b) {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    dist (P.corrected p ((q,q'),t) x) (P.corrected p ((q,q'),s) y) ≤
      4*dist (raw P q q' t x) (raw P q q' s y) := by
  unfold ReferencePath.corrected
  rw [clamp_eq ht, clamp_eq hs]
  simpa only [show (2/(1/2 : ℝ)) = 4 by norm_num] using
    unitize_dist p (by norm_num) (raw_lower P hK h x ht) (raw_lower P hK h y hs)

theorem ReferencePath.corrected_bounds (P : ReferencePath (K := K) L r r') (p : Sph n)
    {q q' : Config (ProbRect a b) n} {D : ℝ} (hq : Admissible D K (q,q'))
    (hr : Admissible D K (r,r')) (hK : 4 ≤ K) (h : dist (q,q') (r,r') < 1/(K : ℝ)) :
    P.corrected p ((q,q'),0) = q ∧ P.corrected p ((q,q'),1) = q' ∧
      (∀ x, LipschitzOnWith (4*(L+2)) (fun t => P.corrected p ((q,q'),t) x) (Set.Icc 0 1)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∀ x, probRectBoundary x → P.corrected p ((q,q'),t) x = q x) ∧
        ∀ x y, probRectEdge x y → dist (P.corrected p ((q,q'),t) x)
          (P.corrected p ((q,q'),t) y) ≤ ((4*(L+2) : ℝ≥0) : ℝ)/K := by
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hδ : 1/(K : ℝ) ≤ 1 := by
    simpa using div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 1) hk
  refine ⟨funext ?_, funext ?_, ?_, ?_⟩
  · intro x
    unfold ReferencePath.corrected raw
    rw [clamp_eq (show (0 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)]
    rw [P.start]
    simp only [sub_zero, one_smul, zero_smul, add_zero, add_sub_cancel]
    rw [unitize_unit]
  · intro x
    unfold ReferencePath.corrected raw
    rw [clamp_eq (show (1 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)]
    rw [P.finish]
    simp only [sub_self, zero_smul, one_smul, add_zero, add_sub_cancel]
    rw [unitize_unit]
  · intro x
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro t ht s hs
    calc
      _ ≤ 4*dist (raw P q q' t x) (raw P q q' s x) :=
        corrected_dist P p hK h x x ht hs
      _ ≤ 4*(((L : ℝ)+2*(1/(K : ℝ)))*dist t s) :=
        mul_le_mul_of_nonneg_left (raw_time P h x ht hs) (by norm_num)
      _ ≤ _ := by
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hδ (dist_nonneg : 0 ≤ dist t s)]
  · intro t ht
    constructor
    · intro x hx
      unfold ReferencePath.corrected raw
      rw [clamp_eq ht, P.perimeter t ht x hx]
      have hq' : q x = q' x := hq.2 x hx
      have hr' : r x = r' x := hr.2 x hx
      change unitize p ((r x : Amb n) + (1-t) • ((q x : Amb n)-(r x : Amb n)) +
        t • ((q' x : Amb n)-(r' x : Amb n))) = q x
      rw [← hq', ← hr']
      have he : (r x : Amb n) + (1-t) • ((q x : Amb n)-(r x : Amb n)) +
          t • ((q x : Amb n)-(r x : Amb n)) = (q x : Amb n) := by
        rw [add_assoc, ← add_smul, sub_add_cancel, one_smul]
        abel
      rw [he, unitize_unit]
    · intro x y hxy
      have hx := raw_close P h x ht
      have hy := raw_close P h y ht
      have hP := P.edge t ht x y hxy
      have hraw : dist (raw P q q' t x) (raw P q q' t y) ≤ ((L : ℝ)+2)/K := by
        change dist (P.path t x : Amb n) (P.path t y : Amb n) ≤ _ at hP
        have h₁ := dist_triangle (raw P q q' t x) (P.path t x : Amb n) (raw P q q' t y)
        have h₂ := dist_triangle (P.path t x : Amb n) (P.path t y : Amb n) (raw P q q' t y)
        rw [dist_comm (P.path t y : Amb n)] at h₂
        rw [add_div, show (2 : ℝ)/K = 1/(K : ℝ)+1/(K : ℝ) by ring]
        linarith
      calc
        _ ≤ 4*dist (raw P q q' t x) (raw P q q' t y) :=
          corrected_dist P p hK h x y ht ht
        _ ≤ 4*(((L : ℝ)+2)/K) := mul_le_mul_of_nonneg_left hraw (by norm_num)
        _ = _ := by push_cast; ring

end

end SigmaModel.ProbPath

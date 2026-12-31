module

public import SigmaModel.Proofs.Compact.Quartic.Quadratic
public import SigmaModel.Statements.Compact.Geometry
import SigmaModel.Proofs.Compact.Fold.FoldContract
import SigmaModel.Proofs.Compact.Fold.BoxRetraction
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Localized integration of fourth jets for CompactQuarticJets (P2:L1023–1027). -/

@[expose] public section

namespace SigmaModel.CompactQuartic

open Compact Filter Set
open scoped Topology
open Bg.PathGeometry

noncomputable section

variable {R n : ℕ} [NeZero R]

structure Contraction (τ u V : ℝ) (o : Site R R) (n : ℕ) where
  path : ℝ → Field R n
  start : ∃ e : Sph n, path 0 = aligned e
  derivable : ∀ t, DifferentiableAt ℝ path t
  inChart : ∀ t ∈ Icc (0 : ℝ) 1, ∃ q : Config (Site R R) n,
    q ∈ chart τ ∧ path t = fun x => (q x : Amb n)
  speed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
    ‖deriv path t x‖ ≤ V * u * siteDist o x

theorem fold_differentiable (e q : Sph n) (t : ℝ) :
    DifferentiableAt ℝ (compactFoldContract e q) t := by
  unfold compactFoldContract
  dsimp only
  exact (DifferentiableAt.cos (differentiableAt_id.mul_const _)).smul_const _ |>.add
    ((DifferentiableAt.sin (differentiableAt_id.mul_const _)).smul_const _)

theorem folded_path (n : ℕ) (hn : 3 ≤ n) :
    ∃ V : ℝ, 0 < V ∧ ∀ (R : ℕ) [NeZero R] (τ u : ℝ)
      (q : Config (Site R R) n), q ∈ chart τ → (∀ e, chord q e ≤ u) →
      ∀ o : Site R R, ∃ P : Contraction τ u V o n,
        P.path = fun t x => compactFoldContract (q o) (q x) t := by
  obtain ⟨V, hV, hfold⟩ := CompactFoldContract.proof n hn
  refine ⟨V, hV, ?_⟩
  intro R _ τ u q hq hu o
  let p (t : ℝ) (x : Site R R) := compactFoldContract (q o) (q x) t
  have hnrm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Site R R) : ‖p t x‖ = 1 :=
    ((hfold (q o) (q x) (q x)).1 t ht).1
  let qt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Config (Site R R) n :=
    fun x => ⟨p t x, mem_sphere_zero_iff_norm.mpr (hnrm t ht x)⟩
  have hd (t : ℝ) : HasDerivAt p (fun x => deriv (fun s => p s x) t) t :=
    hasDerivAt_pi.mpr fun x => (fold_differentiable (q o) (q x) t).hasDerivAt
  refine ⟨⟨p, ⟨q o, funext fun x => (hfold (q o) (q x) (q x)).2.1⟩,
    fun t => (hd t).differentiableAt, ?_, ?_⟩, rfl⟩
  · intro t ht
    refine ⟨qt t ht, ?_, rfl⟩
    intro e
    exact ((hfold (q o) (q e.1) (q e.tip)).1 t ht).2.1.trans_lt (hq e)
  · intro t ht x
    rw [(hd t).deriv]
    calc
      _ ≤ V * ‖(q x : Amb n) - q o‖ := ((hfold (q o) (q x) (q x)).1 t ht).2.2
      _ ≤ V * (siteDist o x * u) :=
        mul_le_mul_of_nonneg_left (chord_distance q hu o x) hV.le
      _ = _ := by ring

omit [NeZero R] in
theorem cons_single_bound {m : ℕ} (A : (Field R n) [×(m + 1)]→L[ℝ] ℝ)
    (I : Fin m → Site R R) (v : Fin m → Amb n) (x : Site R R) (w : Amb n)
    {B : ℝ}
    (h : ∀ a : Amb n, ‖a‖ ≤ 1 →
      |A (Fin.cons (Pi.single x a) (fun j => Pi.single (I j) (v j)))| ≤ B) :
    |A (Fin.cons (Pi.single x w) (fun j => Pi.single (I j) (v j)))| ≤ ‖w‖ * B := by
  by_cases hw : w = 0
  · subst w
    simp only [Pi.single_zero, norm_zero, zero_mul]
    rw [A.map_coord_zero 0 (by simp), abs_zero]
  · have hnorm : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have he : w = ‖w‖ • (‖w‖⁻¹ • w) := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
    nth_rw 1 [he]
    rw [Pi.single_smul, A.cons_smul, smul_eq_mul, abs_mul, abs_of_nonneg (norm_nonneg w)]
    exact mul_le_mul_of_nonneg_left (h _ hnorm.le) (norm_nonneg w)

theorem sum_cons_single {m : ℕ} (A : (Field R n) [×(m + 1)]→L[ℝ] ℝ)
    (a : Fin m → Field R n) (w : Field R n) :
    A (Fin.cons w a) = ∑ x, A (Fin.cons (Pi.single x (w x)) a) := by
  let L := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Field R n) ℝ a).comp
    A.curryLeft
  have he : w = ∑ x, Pi.single x (w x) := by funext x; simp
  change L w = ∑ x, L (Pi.single x (w x))
  rw [← map_sum L, ← he]

private theorem path_step {τ u V B r M : ℝ} {o : Site R R}
    (P : Contraction τ u V o n) (hV : 0 < V) (hu : 0 ≤ u)
    (hB : 0 < B) (hr : 0 < r) (hM : ∑ x, (siteDist o x : ℝ) *
      Real.exp (-(r / 2) * siteDist o x) ≤ M)
    (W : Config (Site R R) n → ℝ)
    (hW : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension W) (ambientChart (chart τ)))
    (m k : ℕ)
    (hflat : ∀ e : Sph n, iteratedFDeriv ℝ m (normalizedExtension W) (aligned e) = 0)
    (hnext : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (I : Fin (m + 1) → Site R R)
      (v : Fin (m + 1) → Amb n), (∃ j, I j = o) → (∀ j, ‖v j‖ ≤ 1) →
      |iteratedFDeriv ℝ (m + 1) (normalizedExtension W) (P.path t)
        (fun j => Pi.single (I j) (v j))| ≤ B * u ^ k * Real.exp (-r * diameter I)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ (I : Fin m → Site R R) (v : Fin m → Amb n),
      (∃ j, I j = o) → (∀ j, ‖v j‖ ≤ 1) →
      |iteratedFDeriv ℝ m (normalizedExtension W) (P.path t)
        (fun j => Pi.single (I j) (v j))| ≤
          (B * V * M) * u ^ (k + 1) * Real.exp (-(r / 2) * diameter I) := by
  intro t ht I v ho hv
  let f := normalizedExtension W
  let a : Fin m → Field R n := fun j => Pi.single (I j) (v j)
  let g (s : ℝ) := iteratedFDeriv ℝ m f (P.path s) a
  let H (s : ℝ) := iteratedFDeriv ℝ (m + 1) f (P.path s)
  let b := (B * V * M) * u ^ (k + 1) * Real.exp (-(r / 2) * diameter I)
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun _ _ => by positivity).trans hM
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g (H s (Fin.cons (deriv P.path s) a)) s := by
    obtain ⟨q, hq, he⟩ := P.inChart s hs
    have hsm : ContDiffAt ℝ (⊤ : ℕ∞) f (P.path s) := by
      rw [he]
      exact smooth_at_config hW hq
    exact jet_path_derivative a (hsm.of_le (by simp)) (P.derivable s)
  have hterm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : Site R R) :
      |H s (Fin.cons (Pi.single x (deriv P.path s x)) a)| ≤
      (V * u * siteDist o x) * (B * u ^ k * Real.exp (-r * diameter (Fin.cons x I))) := by
    refine (cons_single_bound (H s) I v x (deriv P.path s x)
      (B := B * u ^ k * Real.exp (-r * diameter (Fin.cons x I))) (fun w hw => ?_)).trans ?_
    · obtain ⟨j, hj⟩ := ho
      have h := hnext s hs (Fin.cons x I) (Fin.cons w v) ⟨j.succ, by simp [hj]⟩
        (fun j => Fin.cases (by simpa) (fun k => by simpa using hv k) j)
      have he : (fun j : Fin (m + 1) => (Pi.single ((Fin.cons x I : Fin (m + 1) → Site R R) j)
          ((Fin.cons w v : Fin (m + 1) → Amb n) j) : Field R n)) =
          (Fin.cons (Pi.single x w) a : Fin (m + 1) → Field R n) := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j <;> rfl
      rw [he] at h
      exact h
    · exact mul_le_mul_of_nonneg_right (P.speed s hs x) (by positivity)
  have hder (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖H s (Fin.cons (deriv P.path s) a)‖ ≤ b := by
    rw [sum_cons_single, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ x, (V * u * siteDist o x) *
          (B * u ^ k * Real.exp (-r * diameter (Fin.cons x I))) :=
        Finset.sum_le_sum fun x _ => hterm s hs x
      _ ≤ ∑ x, (B * V * u ^ (k + 1) * Real.exp (-(r / 2) * diameter I)) *
          ((siteDist o x : ℝ) * Real.exp (-(r / 2) * siteDist o x)) := by
        apply Finset.sum_le_sum
        intro x _
        have hd₁ : (diameter I : ℝ) ≤ diameter (Fin.cons x I) :=
          by exact_mod_cast diameter_cons_ge I x
        have hd₂ : (siteDist o x : ℝ) ≤ diameter (Fin.cons x I) :=
          by exact_mod_cast diameter_cons_dist I x o ho
        have he : Real.exp (-r * diameter (Fin.cons x I)) ≤
            Real.exp (-(r / 2) * diameter I) * Real.exp (-(r / 2) * siteDist o x) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith
        calc
          _ ≤ (V * u * siteDist o x) * (B * u ^ k *
              (Real.exp (-(r / 2) * diameter I) *
                Real.exp (-(r / 2) * siteDist o x))) := by gcongr
          _ = _ := by rw [pow_succ]; ring
      _ ≤ b := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq (by dsimp [b]; ring)
  obtain ⟨e, he⟩ := P.start
  have hg0 : g 0 = 0 := by
    dsimp only [g, f]
    rw [he, hflat e]
    rfl
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := 1) (fun s hs => (hd s hs).hasDerivWithinAt)
    (fun s hs => hder s ⟨hs.1, hs.2.le⟩) t ht
  rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero] at hmv
  exact hmv.trans (mul_le_of_le_one_right hb ht.2)

theorem path_bounds {τ u V B r M : ℝ} {o : Site R R}
    (P : Contraction τ u V o n) (hV : 0 < V) (hu : 0 ≤ u)
    (hB : 0 < B) (hr : 0 < r) (hM : 0 < M)
    (hmass : ∑ x, (siteDist o x : ℝ) * Real.exp (-(r / 8) * siteDist o x) ≤ M)
    (W : Config (Site R R) n → ℝ) (hW : IsRegularEnergy τ B r W)
    (hflat : ∀ e : Sph n, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      iteratedFDeriv ℝ m (normalizedExtension W) (aligned e) = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ∀ (I : Fin m → Site R R) (v : Fin m → Amb n),
      (∃ j, I j = o) → (∀ j, ‖v j‖ ≤ 1) →
      |iteratedFDeriv ℝ m (normalizedExtension W) (P.path t)
        (fun j => Pi.single (I j) (v j))| ≤
      (B * V * M + B * V * M * V * M + B * V * M * V * M * V * M) *
        u ^ (4 - m) * Real.exp (-(r / 8) * diameter I) := by
  have hmass' (a : ℝ) (ha : r / 8 ≤ a / 2) :
      ∑ x, (siteDist o x : ℝ) * Real.exp (-(a / 2) * siteDist o x) ≤ M :=
    (Finset.sum_le_sum (g := fun x => (siteDist o x : ℝ) *
      Real.exp (-(r / 8) * siteDist o x)) (fun x _ => by gcongr)).trans hmass
  have h₄ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (I : Fin 4 → Site R R) (v : Fin 4 → Amb n) (_ : ∃ j, I j = o)
      (hv : ∀ j, ‖v j‖ ≤ 1) :
      |iteratedFDeriv ℝ 4 (normalizedExtension W) (P.path t)
        (fun j => Pi.single (I j) (v j))| ≤ B * u ^ 0 * Real.exp (-r * diameter I) := by
    obtain ⟨q, hq, he⟩ := P.inChart t ht
    rw [he, pow_zero, mul_one]
    exact hW.2.2.1 q hq 4 (by decide) le_rfl I v hv
  have h₃ := path_step P hV hu hB hr (hmass' r (by linarith)) W hW.1 3 0
    (fun e => hflat e 3 (by decide) le_rfl) h₄
  have h₂ := path_step P hV hu (show 0 < B * V * M by positivity)
    (show 0 < r / 2 by positivity) (hmass' (r / 2) (by linarith))
    W hW.1 2 1 (fun e => hflat e 2 (by decide) (by decide)) h₃
  have h₁ := path_step P hV hu (show 0 < B * V * M * V * M by positivity)
    (show 0 < r / 2 / 2 by positivity) (hmass' (r / 2 / 2) (by linarith))
    W hW.1 1 2 (fun e => hflat e 1 (by decide) (by decide)) h₂
  intro t ht m hm hm' I v ho hv
  interval_cases m
  · refine (h₁ t ht I v ho hv).trans ?_
    norm_num
    rw [show r / 2 / 2 / 2 = r / 8 by ring]
    gcongr
    linarith [show 0 ≤ B * V * M by positivity,
      show 0 ≤ B * V * M * V * M by positivity]
  · refine (h₂ t ht I v ho hv).trans ?_
    norm_num
    apply mul_le_mul
    · gcongr
      linarith [show 0 ≤ B * V * M by positivity,
        show 0 ≤ B * V * M * V * M * V * M by positivity]
    · rw [Real.exp_le_exp]
      nlinarith [Nat.cast_nonneg (α := ℝ) (diameter I)]
    · positivity
    · positivity
  · refine (h₃ t ht I v ho hv).trans ?_
    norm_num
    gcongr <;> try positivity
    all_goals linarith [show 0 ≤ B * V * M * V * M by positivity,
      show 0 ≤ B * V * M * V * M * V * M by positivity]

theorem fold_agrees_of_chord {e q : Sph n}
    (h : ‖(q : Amb n) - e‖ ≤ 1 / 2) :
    Real.arccos (inner ℝ (e : Amb n) (q : Amb n)) ≤ Real.pi / 4 := by
  have hsq : ‖(q : Amb n) - e‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    gcongr
  rw [norm_sub_sq_real, spin_norm, spin_norm, real_inner_comm (e : Amb n)] at hsq
  have hinner : √2 / 2 ≤ inner ℝ (e : Amb n) (q : Amb n) := by
    have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    have hsn := Real.sqrt_nonneg 2
    nlinarith
  rw [← Real.arccos_cos (x := Real.pi / 4) (by positivity) (by linarith [Real.pi_pos])]
  exact Real.arccos_le_arccos (by rw [Real.cos_pi_div_four]; exact hinner)

theorem locality_with_diameter {τ B r : ℝ} {W : Config (Site R R) n → ℝ}
    (hW : IsRegularEnergy τ B r W) (hB : 0 < B) (hr : 0 < r)
    {q q' : Config (Site R R) n} (hq : q ∈ chart τ) (hq' : q' ∈ chart τ)
    {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 3) (I : Fin m → Site R R)
    (v : Fin m → Amb n) (hv : ∀ j, ‖v j‖ ≤ 1) (j : Fin m) (s : ℕ)
    (h : ∀ x, siteDist x (I j) ≤ s → q x = q' x) :
    |jet W q I v - jet W q' I v| ≤
      2 * B * Real.exp (-(r / 2) * s) * Real.exp (-(r / 2) * diameter I) := by
  have h₁ := hW.2.2.2 q hq q' hq' m hm hm' I v hv j s h
  have h₂ := abs_sub_le (jet W q I v) 0 (jet W q' I v)
  simp only [sub_zero, zero_sub, abs_neg] at h₂
  have h₃ := h₂.trans (add_le_add (hW.2.2.1 q hq m hm (by omega) I v hv)
    (hW.2.2.1 q' hq' m hm (by omega) I v hv))
  rw [mul_assoc, ← Real.exp_add]
  by_cases hs : s ≤ diameter I
  · refine h₃.trans ?_
    rw [← two_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    have hs' : (s : ℝ) ≤ diameter I := by exact_mod_cast hs
    nlinarith
  · refine h₁.trans ?_
    have hs' : (diameter I : ℝ) ≤ s := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hs))
    have he : Real.exp (-r * s) ≤
        Real.exp (-(r / 2) * s + -(r / 2) * diameter I) := by
      rw [Real.exp_le_exp]
      nlinarith
    calc
      _ ≤ B * Real.exp (-(r / 2) * s + -(r / 2) * diameter I) :=
        mul_le_mul_of_nonneg_left he hB.le
      _ ≤ _ := by gcongr; linarith

theorem fold_error_scale {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    Real.exp (-(r / 2) * ⌊1 / (2 * u)⌋₊) ≤
      Real.exp (r / 2) * (6 / (r / 4) ^ 3) * u ^ 3 := by
  have hs := Nat.lt_floor_add_one (1 / (2 * u))
  have he : -(r / 2) * (⌊1 / (2 * u)⌋₊ : ℝ) ≤ r / 2 + -(r / 4) / u := by
    have h := mul_le_mul_of_nonneg_left hs.le (show 0 ≤ r / 2 by positivity)
    have heq : r / 2 * (1 / (2 * u)) = (r / 4) / u := by ring
    rw [heq] at h
    rw [neg_div]
    linarith [h]
  calc
    _ ≤ Real.exp (r / 2 + -(r / 4) / u) := Real.exp_le_exp.mpr he
    _ = Real.exp (r / 2) * Real.exp (-(r / 4) / u) := Real.exp_add _ _
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      have h := exp_reciprocal_power (show 0 < r / 4 by positivity) hu 3
      norm_num [Nat.factorial] at h
      exact h

theorem quartic_global (n : ℕ) (hn : 3 ≤ n) {B r : ℝ}
    (hB : 0 < B) (hr : 0 < r) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (R : ℕ) [NeZero R] (τ : ℝ) (W : Config (Site R R) n → ℝ),
      IsRegularEnergy τ B r W →
      (∀ e : Sph n, ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
        iteratedFDeriv ℝ m (normalizedExtension W) (aligned e) = 0) →
      ∀ q ∈ chart τ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (∀ e, chord q e ≤ u) →
      ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ (I : Fin m → Site R R) (v : Fin m → Amb n),
        (∀ j, ‖v j‖ ≤ 1) →
        |jet W q I v| ≤ D * u ^ (4 - m) * Real.exp (-(r / 8) * diameter I) := by
  obtain ⟨V, hV, hpath⟩ := folded_path n hn
  obtain ⟨M, hM, hmass⟩ := weighted_exp_mass (show 0 < r / 8 by positivity)
  obtain ⟨_, _, hfold⟩ := CompactFoldContract.proof n hn
  let A := B * V * M + B * V * M * V * M + B * V * M * V * M * V * M
  let E := 2 * B * Real.exp (r / 2) * (6 / (r / 4) ^ 3)
  refine ⟨A + E, by dsimp [A, E]; positivity, ?_⟩
  intro R _ τ W hW hflat q hq u hu hu' hc m hm hm' I v hv
  let j : Fin m := ⟨0, hm⟩
  let o := I j
  by_cases hz : u = 0
  · have hqconst : (fun x => (q x : Amb n)) = aligned (q o) := by
      funext x
      have h := chord_distance q hc o x
      rw [hz, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
      exact h
    unfold jet
    rw [hqconst, hflat _ m hm hm', zero_apply, abs_zero]
    positivity
  have hup := lt_of_le_of_ne hu (Ne.symm hz)
  obtain ⟨P, hp⟩ := hpath R τ u q hq hc o
  have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨q', hq', hq'p⟩ := P.inChart 1 ht
  have h := path_bounds P hV hu hB hr hM (hmass R o) W hW hflat
    1 ht m hm hm' I v ⟨j, rfl⟩ hv
  rw [hq'p] at h
  change |jet W q' I v| ≤ A * u ^ (4 - m) * Real.exp (-(r / 8) * diameter I) at h
  let s := ⌊1 / (2 * u)⌋₊
  have hagree (x : Site R R) (hx : siteDist x o ≤ s) : q x = q' x := by
    have hdx : (siteDist o x : ℝ) ≤ 1 / (2 * u) := by
      rw [dist_comm]
      exact (Nat.cast_le.mpr hx).trans (Nat.floor_le (by positivity))
    have hdist := chord_distance q hc o x
    have hsmall : ‖(q x : Amb n) - q o‖ ≤ 1 / 2 := by
      refine hdist.trans ((mul_le_mul_of_nonneg_right hdx hu).trans_eq ?_)
      field_simp
    have hf := (hfold (q o) (q x) (q x)).2.2 (fold_agrees_of_chord hsmall)
    apply Subtype.ext
    have hco := congrFun (hq'p.symm.trans (congrFun hp 1)) x
    exact hf.symm.trans hco.symm
  have herr := locality_with_diameter hW hB hr hq hq' hm hm' I v hv j s hagree
  have hpower : u ^ 3 ≤ u ^ (4 - m) := by
    interval_cases m <;> norm_num
    · have h := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu')
      nlinarith
    · have h := mul_nonneg hu (sub_nonneg.mpr hu')
      have h' := mul_nonneg hu h
      nlinarith
  have hdec : Real.exp (-(r / 2) * diameter I) ≤ Real.exp (-(r / 8) * diameter I) := by
    rw [Real.exp_le_exp]
    nlinarith [Nat.cast_nonneg (α := ℝ) (diameter I)]
  have herror : |jet W q I v - jet W q' I v| ≤
      E * u ^ (4 - m) * Real.exp (-(r / 8) * diameter I) := by
    refine herr.trans ?_
    have hh := fold_error_scale hr hup
    calc
      _ ≤ (2 * B) * (Real.exp (r / 2) * (6 / (r / 4) ^ 3) * u ^ 3) *
          Real.exp (-(r / 2) * diameter I) := by gcongr
      _ = E * u ^ 3 * Real.exp (-(r / 2) * diameter I) := by dsimp [E]; ring
      _ ≤ _ := by
        apply mul_le_mul
        · gcongr
        · exact hdec
        · positivity
        · dsimp [E]; positivity
  have htri : |jet W q I v| ≤ |jet W q I v - jet W q' I v| + |jet W q' I v| := by
    have hh := abs_sub_le (jet W q I v) (jet W q' I v) 0
    simpa using hh
  refine htri.trans ((add_le_add herror h).trans_eq ?_)
  ring

theorem local_retract {τ u rad : ℝ} (hR : 3 ≤ R) (q : Config (Site R R) n)
    (hq : q ∈ chart τ) (hu : 0 ≤ u) (hrad : 4 ≤ rad) (o : Site R R)
    (hc : ∀ e : Bond R, (bondDistance o e : ℝ) ≤ rad → chord q e ≤ u) :
    ∃ q' : Config (Site R R) n, q' ∈ chart τ ∧ (∀ e, chord q' e ≤ u) ∧
      ∀ x, siteDist x o ≤ ⌊rad / 4⌋₊ → q x = q' x := by
  by_cases hsmall : (R : ℝ) ≤ rad
  · refine ⟨q, hq, fun e => hc e ?_, fun _ _ => rfl⟩
    exact (Nat.cast_le.mpr ((min_le_left _ _).trans (siteDist_le_side o e.1))).trans hsmall
  let s := ⌊rad / 4⌋₊
  have hs : (s : ℝ) ≤ rad / 4 := Nat.floor_le (by linarith)
  have h4 : 4 * s ≤ R := by
    exact_mod_cast (show 4 * (s : ℝ) ≤ (R : ℝ) by linarith)
  obtain ⟨f, hf, hfix, hstep, _⟩ := CompactBoxRetraction.proof R hR o s (Or.inl h4)
  let q' : Config (Site R R) n := q ∘ f
  refine ⟨q', ?_, ?_, ?_⟩
  · intro e
    change ‖(q (f e.1) : Amb n) - q (f e.tip)‖ < τ
    rw [norm_sub_rev]
    exact chord_lt_of_dist_le_one q hq _ _ (hstep e.1 e.2)
  · intro e
    change ‖(q (f e.1) : Amb n) - q (f e.tip)‖ ≤ u
    rw [norm_sub_rev]
    refine local_chord_of_dist_le_one q o _ _ s (hstep e.1 e.2)
      (ball_dist_le o _ s (hf e.1)) (fun e' he' => hc e' ?_) hu
    have he : (bondDistance o e' : ℝ) ≤ 2 * (s : ℝ) + 1 := by exact_mod_cast he'
    linarith
  · intro x hx
    change q x = q (f x)
    rw [hfix x (ball_contains_dist o x s (by simpa only [dist_comm o x] using hx))]

theorem local_radius {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 16) :
    4 ≤ u ^ (-1 / 2 : ℝ) := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsq := Real.sq_sqrt hu.le
  have h : Real.sqrt u ≤ 1 / 4 := by nlinarith
  rw [inv_eq_one_div, le_div_iff₀ hs]
  linarith

theorem local_error_scale {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    Real.exp (-r * ⌊u ^ (-1 / 2 : ℝ) / 4⌋₊) ≤
      Real.exp r * (720 / (r / 4) ^ 6) * u ^ 3 := by
  let z := Real.sqrt u
  have hz : 0 < z := Real.sqrt_pos.mpr hu
  have hrpow : u ^ (-1 / 2 : ℝ) = z⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have hs := Nat.lt_floor_add_one (z⁻¹ / 4)
  have he : -r * (⌊z⁻¹ / 4⌋₊ : ℝ) ≤ r + -(r / 4) / z := by
    have h := mul_le_mul_of_nonneg_left hs.le hr.le
    rw [show r * (z⁻¹ / 4) = (r / 4) / z by ring] at h
    rw [neg_div]
    linarith [h]
  calc
    _ ≤ Real.exp (r + -(r / 4) / z) := Real.exp_le_exp.mpr he
    _ = Real.exp r * Real.exp (-(r / 4) / z) := Real.exp_add _ _
    _ ≤ Real.exp r * (720 / (r / 4) ^ 6 * z ^ 6) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      have h := exp_reciprocal_power (show 0 < r / 4 by positivity) hz 6
      norm_num [Nat.factorial] at h
      exact h
    _ = _ := by
      rw [show z ^ 6 = (z ^ 2) ^ 3 by ring, show z ^ 2 = u from Real.sq_sqrt hu.le]
      ring

theorem quartic_local {B r D : ℝ} (hB : 0 < B) (hr : 0 < r) (hD : 0 < D)
    {τ : ℝ} (hτ : τ ≤ 1 / 16) (hR : 3 ≤ R)
    (W : Config (Site R R) n → ℝ) (hW : IsRegularEnergy τ B r W)
    (hglobal : ∀ q ∈ chart τ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (∀ e, chord q e ≤ u) →
      ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ (I : Fin m → Site R R) (v : Fin m → Amb n),
        (∀ j, ‖v j‖ ≤ 1) →
        |jet W q I v| ≤ D * u ^ (4 - m) * Real.exp (-(r / 8) * diameter I)) :
    ∀ q ∈ chart τ, ∀ u : ℝ, 0 < u → u ≤ τ →
      ∀ x v, ‖v‖ ≤ 1 →
      (∀ e, (bondDistance x e : ℝ) ≤ u ^ (-1 / 2 : ℝ) → chord q e ≤ u) →
      |jet W q ![x] ![v]| ≤ (D + B * Real.exp r * (720 / (r / 4) ^ 6)) * u ^ 3 := by
  intro q hq u hu huτ x v hv hc
  let rad := u ^ (-1 / 2 : ℝ)
  obtain ⟨q', hq', hc', hagree⟩ := local_retract hR q hq hu.le
    (local_radius hu (huτ.trans hτ)) x hc
  have hv' : ∀ j : Fin 1, ‖(![v] : Fin 1 → Amb n) j‖ ≤ 1 := by
    intro j
    fin_cases j
    exact hv
  have hu1 : u ≤ 1 := by linarith
  have hjet := hglobal q' hq' u hu.le hu1 hc' 1 le_rfl (by decide) ![x] ![v] hv'
  have hjet' : |jet W q' ![x] ![v]| ≤ D * u ^ 3 := by
    refine hjet.trans ?_
    change D * u ^ 3 * Real.exp (-(r / 8) * diameter ![x]) ≤ D * u ^ 3
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  have he := hW.2.2.2 q hq q' hq' 1 le_rfl (by decide) ![x] ![v] hv' 0
    ⌊rad / 4⌋₊ hagree
  have he' : |jet W q ![x] ![v] - jet W q' ![x] ![v]| ≤
      B * (Real.exp r * (720 / (r / 4) ^ 6)) * u ^ 3 := by
    refine he.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (local_error_scale hr hu) hB.le
  have htri := abs_sub_le (jet W q ![x] ![v]) (jet W q' ![x] ![v]) 0
  simp only [sub_zero] at htri
  refine htri.trans ((add_le_add he' hjet').trans_eq ?_)
  ring

end

end SigmaModel.CompactQuartic

namespace SigmaModel

open Compact CompactQuartic

/-- The quartic Taylor and local force bounds of P2:L1021–1027. -/
theorem CompactQuarticJets.proof : CompactQuarticJets.Stmt := by
  intro n hn C c Cstar csp hC hc hCs hcsp
  obtain ⟨B, r, hB, hr, hreg⟩ := remainder_regular n hC hc hCs hcsp
  obtain ⟨A, hA, hglobal⟩ := quartic_global n hn hB hr
  let D := A + B * Real.exp r * (720 / (r / 4) ^ 6)
  refine ⟨D, r / 8, 1 / 16, by dsimp [D]; positivity, by positivity,
    by norm_num, by norm_num, ?_⟩
  intro R _ hR τ hτ hτ' U K hU hK hKbound
  have hreg' := hreg R τ U K hU hKbound
  have hflat := fun e m hm hm' => remainder_aligned_flat hU hK hτ e m hm hm'
  have h := hglobal R τ (remainder K U) hreg' hflat
  refine ⟨?_, quartic_local hB hr hA hτ' hR (remainder K U) hreg' h⟩
  intro q hq u hu huτ hc' m hm hm' I v hv
  refine (h q hq u hu (by linarith) hc' m hm hm' I v hv).trans ?_
  have hAD : A ≤ D := le_add_of_nonneg_right (by positivity)
  gcongr

end SigmaModel

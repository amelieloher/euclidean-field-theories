module

public import SigmaModel.Proofs.Euclid.TreeSums.Counting
public import SigmaModel.Proofs.Euclid.TreeSums.Geometry

/-! # EuclidTreeSummation and EuclidMarkedTreeSummation, P2:L2641, L2652 and L2679–2694. -/

public section

open Finset

namespace SigmaModel
namespace EuclidTreeSums

noncomputable section

private theorem label_length {κ : Type} {v m : ℕ} (loc : Fin m → Fin v)
    (label : Fin m → κ) (k : Fin v) :
    (euclidTreeExternal loc label k).length = (univ.filter (fun i => loc i = k)).card := by
  simp [euclidTreeExternal]

private theorem internal_length {ι : Type} {v : ℕ} (parent : Fin v → Fin v)
    (left right : EuclidTreeEdge v → ι) (k : Fin v) :
    (euclidTreeInternal parent left right k).length =
      (univ.filter (fun e : EuclidTreeEdge v => parent e.1 = k)).card +
        (if k.val = 0 then 0 else 1) := by
  have h : (univ.filter (fun e : EuclidTreeEdge v => e.1 = k)).card =
      (if k.val = 0 then 0 else 1) := by
    split
    next hk =>
      have he : (univ.filter (fun e : EuclidTreeEdge v => e.1 = k)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        have he' := (mem_filter.mp he).2
        have hp := e.2
        rw [he', hk] at hp
        omega
      simp [he]
    next hk =>
      let e : EuclidTreeEdge v := ⟨k, by omega⟩
      have he : (univ.filter (fun e : EuclidTreeEdge v => e.1 = k)) = {e} := by
        ext f
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hf => Subtype.ext hf, fun hf => congrArg Subtype.val hf⟩
      simp [he]
  simp only [euclidTreeInternal, List.length_append, List.length_map, length_toList, h]
  omega

private theorem degree_length {ι κ : Type} {v m : ℕ} (parent : Fin v → Fin v)
    (loc : Fin m → Fin v) (label : Fin m → κ)
    (left right : EuclidTreeEdge v → ι) (k : Fin v) :
    (euclidTreeExternal loc label k).length + (euclidTreeInternal parent left right k).length =
      euclidTreeDegree parent loc k := by
  rw [label_length, internal_length, euclidTreeDegree, Nat.add_assoc]

private theorem label_mem {κ : Type} {v m : ℕ} (loc : Fin m → Fin v)
    (label : Fin m → κ) (i : Fin m) :
    label i ∈ euclidTreeExternal loc label (loc i) := by
  unfold euclidTreeExternal
  exact List.mem_map.mpr ⟨i, by simp, rfl⟩

private theorem internal_left_mem {ι : Type} {v : ℕ} (parent : Fin v → Fin v)
    (left right : EuclidTreeEdge v → ι) (e : EuclidTreeEdge v) :
    left e ∈ euclidTreeInternal parent left right (parent e.1) := by
  unfold euclidTreeInternal
  exact List.mem_append_right _ (List.mem_map.mpr ⟨e, by simp, rfl⟩)

private theorem internal_right_mem {ι : Type} {v : ℕ} (parent : Fin v → Fin v)
    (left right : EuclidTreeEdge v → ι) (e : EuclidTreeEdge v) :
    right e ∈ euclidTreeInternal parent left right e.1 := by
  unfold euclidTreeInternal
  exact List.mem_append_left _ (List.mem_map.mpr ⟨e, by simp, rfl⟩)

private def spatialArguments {ι κ S : Type} {v m : ℕ}
    (parent : Fin v → Fin v) (loc : Fin m → Fin v) (label : Fin m → κ)
    (fine : ι → S) (site : κ → S) (keep : κ → Bool)
    (left right : EuclidTreeEdge v → ι) (k : Fin v) : List S :=
  ((euclidTreeExternal loc label k).filter keep).map site ++
    (euclidTreeInternal parent left right k).map fine

private theorem spatial_label {ι κ S : Type} {v m : ℕ}
    (parent : Fin v → Fin v) (loc : Fin m → Fin v) (label : Fin m → κ)
    (fine : ι → S) (site : κ → S) (keep : κ → Bool)
    (left right : EuclidTreeEdge v → ι) (i : Fin m) (hi : keep (label i) = true) :
    site (label i) ∈ spatialArguments parent loc label fine site keep left right (loc i) := by
  apply List.mem_append_left
  apply List.mem_map.mpr
  exact ⟨label i, List.mem_filter.mpr ⟨label_mem loc label i, hi⟩, rfl⟩

private theorem spatial_left {ι κ S : Type} {v m : ℕ}
    (parent : Fin v → Fin v) (loc : Fin m → Fin v) (label : Fin m → κ)
    (fine : ι → S) (site : κ → S) (keep : κ → Bool)
    (left right : EuclidTreeEdge v → ι) (e : EuclidTreeEdge v) :
    fine (left e) ∈ spatialArguments parent loc label fine site keep left right (parent e.1) := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨left e, internal_left_mem parent left right e, rfl⟩

private theorem spatial_right {ι κ S : Type} {v m : ℕ}
    (parent : Fin v → Fin v) (loc : Fin m → Fin v) (label : Fin m → κ)
    (fine : ι → S) (site : κ → S) (keep : κ → Bool)
    (left right : EuclidTreeEdge v → ι) (e : EuclidTreeEdge v) :
    fine (right e) ∈ spatialArguments parent loc label fine site keep left right e.1 := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨right e, internal_right_mem parent left right e, rfl⟩

private theorem product_decay {α : Type*} [Fintype α]
    (F D t : α → ℝ) (r : ℝ) (hF : ∀ k, 0 ≤ F k)
    (h : ∀ k, F k ≤ D k * Real.exp (-r * t k)) :
    ∏ k, F k ≤ (∏ k, D k) * Real.exp (-r * ∑ k, t k) := by
  calc
    ∏ k, F k ≤ ∏ k, D k * Real.exp (-r * t k) :=
      prod_le_prod₀ (fun k _ => hF k) (fun k _ => h k)
    _ = _ := by rw [prod_mul_distrib, ← Real.exp_sum, mul_sum]

private theorem kernel_bound {ι S : Type} [PseudoMetricSpace ι] [PseudoMetricSpace S]
    (d : ℕ) (γ a M η offset scale : ℝ) (fine : ι → S)
    (hγ : 0 < γ) (ha : 0 < a) (hM : 0 ≤ M) (hη : 0 < η) (hs : 0 < scale)
    (hcomp : ∀ x y, dist (fine x) (fine y) ≤ offset + scale * dist x y) :
    let r := min η (euclidRate γ a M / scale)
    0 < r ∧ ∀ x y, (d : ℝ)^2 * euclidKernel γ a M x y ≤
      ((d : ℝ)^2 * (2/γ) * Real.exp (r * offset)) * Real.exp (-r * dist (fine x) (fine y)) := by
  dsimp only
  let r := min η (euclidRate γ a M / scale)
  have hrate : 0 < euclidRate γ a M := by
    unfold euclidRate
    exact lt_min ha (Real.sqrt_pos.mpr (by positivity))
  have hr : 0 < r := lt_min hη (div_pos hrate hs)
  refine ⟨hr, fun x y => ?_⟩
  have hre : r * scale ≤ euclidRate γ a M :=
    (le_div_iff₀ hs).mp (min_le_right _ _)
  have h1 := mul_le_mul_of_nonneg_left (hcomp x y) hr.le
  have h2 := mul_le_mul_of_nonneg_right hre (dist_nonneg (x := x) (y := y))
  have hexp : -euclidRate γ a M * dist x y ≤ r * offset + -r * dist (fine x) (fine y) := by
    nlinarith only [h1, h2]
  change (d : ℝ)^2 * euclidKernel γ a M x y ≤
    ((d : ℝ)^2 * (2/γ) * Real.exp (r * offset)) * Real.exp (-r * dist (fine x) (fine y))
  unfold euclidKernel
  rw [← mul_assoc, mul_assoc ((d : ℝ)^2 * (2/γ)), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)

private theorem radial_product_sum {ι : Type} [Fintype ι] {v : ℕ}
    (f : ι → ℝ) (Q : ℝ) (hf : ∀ x, 0 ≤ f x) (hQ : ∑ y, f y ≤ Q) :
    (∑ left : EuclidTreeEdge v → ι, ∑ right : EuclidTreeEdge v → ι,
      (∏ e, f (left e)) * ∏ e, f (right e)) ≤ (Q^2)^(v-1) := by
  classical
  have hsum : (∑ left : EuclidTreeEdge v → ι, ∏ e, f (left e)) =
      (∑ y, f y)^(v-1) := by
    rw [← Fintype.prod_sum]
    simp [prod_const, edge_card]
  have hn := sum_nonneg (fun y (_ : y ∈ univ) => hf y)
  calc
    (∑ left : EuclidTreeEdge v → ι, ∑ right : EuclidTreeEdge v → ι,
      (∏ e, f (left e)) * ∏ e, f (right e)) =
        (∑ left : EuclidTreeEdge v → ι, ∏ e, f (left e)) *
        (∑ right : EuclidTreeEdge v → ι, ∏ e, f (right e)) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro left _
          rw [mul_sum]
    _ = ((∑ y, f y)^2)^(v-1) := by rw [hsum, ← mul_pow, ← pow_two]
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hn hQ 2) _

private theorem reserve_decay {v m : ℕ} (hv : 2 ≤ v) (hm : 2 ≤ m)
    (hvm : v ≤ 2*m) (r ρ T E U B : ℝ) (L R : EuclidTreeEdge v → ℝ)
    (hρ : 0 ≤ ρ) (hr : r = (4*m : ℝ) * ρ)
    (hT : 0 ≤ T) (hE : 0 ≤ E) (hU : U ≤ T) (hB : B ≤ T + E)
    (hL : ∀ e, L e ≤ T) (hR : ∀ e, R e ≤ T) :
    Real.exp (-r * (T+E)) ≤ Real.exp (-ρ * (U+B)) *
      (∏ e, Real.exp (-ρ * L e)) * ∏ e, Real.exp (-ρ * R e) := by
  have hl := sum_le_sum (fun e (_ : e ∈ univ) => hL e)
  have hright := sum_le_sum (fun e (_ : e ∈ univ) => hR e)
  simp only [sum_const, card_univ, edge_card, nsmul_eq_mul] at hl hright
  have hv' : 1 ≤ v := by omega
  rw [Nat.cast_sub hv', Nat.cast_one] at hl hright
  have hvm' : (v : ℝ) ≤ 2*m := by exact_mod_cast hvm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hbound : U+B+(∑ e, L e)+(∑ e, R e) ≤ (4*m : ℝ)*(T+E) := by
    nlinarith only [hl, hright, hU, hB, mul_le_mul_of_nonneg_right hvm' hT,
      mul_nonneg (show 0 ≤ (4*m : ℝ)-1 by linarith) hE]
  have hcost := mul_le_mul_of_nonneg_left hbound hρ
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [← mul_sum, ← mul_sum, hr]
  nlinarith only [hcost]

private def spatialCost {S : Type} [PseudoMetricSpace S] {v : ℕ}
    (xs : Fin v → List S) (left right : EuclidTreeEdge v → S) : ℝ :=
  (∑ k, euclidDiameter (xs k)) + ∑ e, dist (left e) (right e)

private theorem spatialCost_nonneg {S : Type} [PseudoMetricSpace S] {v : ℕ}
    (xs : Fin v → List S) (left right : EuclidTreeEdge v → S) :
    0 ≤ spatialCost xs left right :=
  add_nonneg (sum_nonneg (fun k _ => diameter_nonneg (xs k)))
    (sum_nonneg (fun _ _ => dist_nonneg))

private theorem weight_decay {v : ℕ}
    (K : EuclidTreeEdge v → ℝ) (A D : Fin v → ℝ)
    (H r η : ℝ) (edge : EuclidTreeEdge v → ℝ) (diam extra : Fin v → ℝ)
    (hr : r ≤ η) (hH : 0 ≤ H) (hK0 : ∀ e, 0 ≤ K e) (hA0 : ∀ k, 0 ≤ A k)
    (hD : ∀ k, 0 ≤ D k) (hdiam : ∀ k, 0 ≤ diam k) (hextra : ∀ k, 0 ≤ extra k)
    (hK : ∀ e, K e ≤ H * Real.exp (-r * edge e))
    (hA : ∀ k, A k ≤ D k * Real.exp (-η * (diam k + extra k))) :
    (∏ e, K e) * ∏ k, A k ≤ H^(v-1) * (∏ k, D k) *
      Real.exp (-r * ((∑ k, diam k) + (∑ e, edge e) + ∑ k, extra k)) := by
  have he := product_decay K (fun _ => H) edge r hK0 hK
  rw [prod_const, card_univ, edge_card] at he
  have hv := product_decay A D (fun k => diam k + extra k) r hA0 (fun k => by
    refine (hA k).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hD k))
    have h := mul_le_mul_of_nonneg_right hr (add_nonneg (hdiam k) (hextra k))
    linarith)
  rw [sum_add_distrib] at hv
  calc
    _ ≤ (H^(v-1) * Real.exp (-r * ∑ e, edge e)) *
        ((∏ k, D k) * Real.exp (-r * ((∑ k, diam k) + ∑ k, extra k))) :=
      mul_le_mul he hv (prod_nonneg (fun k _ => hA0 k)) (by positivity)
    _ = _ := by
      rw [show -r * ((∑ k, diam k) + (∑ e, edge e) + ∑ k, extra k) =
        -r * (∑ e, edge e) + -r * ((∑ k, diam k) + ∑ k, extra k) by ring, Real.exp_add]
      ring

private theorem metric_reserve {ι κ S : Type} [PseudoMetricSpace S]
    {v m : ℕ} (hv : 2 ≤ v) (hm : 2 ≤ m) (parent : Fin v → Fin v)
    (loc : Fin m → Fin v) (label : Fin m → κ) (ht : EuclidTreeValid parent loc)
    (fine : ι → S) (site : κ → S) (keep : κ → Bool) (i0 : Fin m)
    (hi0 : keep (label i0) = true)
    (left right : EuclidTreeEdge v → ι) (r ρ E B : ℝ)
    (hρ : 0 ≤ ρ) (hr : r = (4*m : ℝ)*ρ) (hE : 0 ≤ E)
    (hB : B ≤ spatialCost (spatialArguments parent loc label fine site keep left right)
      (fine ∘ left) (fine ∘ right) + E) :
    let xs := spatialArguments parent loc label fine site keep left right
    let T := spatialCost xs (fine ∘ left) (fine ∘ right)
    let U := euclidDiameter (((List.ofFn label).filter keep).map site)
    let f := fun y : ι => Real.exp (-ρ * dist (site (label i0)) (fine y))
    Real.exp (-r * (T+E)) ≤ Real.exp (-ρ * (U+B)) *
      (∏ e, f (left e)) * ∏ e, f (right e) := by
  dsimp only
  let xs := spatialArguments parent loc label fine site keep left right
  let T := spatialCost xs (fine ∘ left) (fine ∘ right)
  let U := euclidDiameter (((List.ofFn label).filter keep).map site)
  have hT : 0 ≤ T := spatialCost_nonneg xs (fine ∘ left) (fine ∘ right)
  have hdist (i j : Fin v) (x y : S) (hx : x ∈ xs i) (hy : y ∈ xs j) :
      dist x y ≤ T :=
    tree_dist_le parent xs (fine ∘ left) (fine ∘ right) ht.2.1
      (spatial_left parent loc label fine site keep left right)
      (spatial_right parent loc label fine site keep left right) i j hx hy
  have hU : U ≤ T := by
    apply diameter_le _ _ hT
    intro x hx y hy
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp hk).1
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp hl).1
    exact hdist _ _ _ _
      (spatial_label parent loc label fine site keep left right i (List.mem_filter.mp hk).2)
      (spatial_label parent loc label fine site keep left right j (List.mem_filter.mp hl).2)
  have hx0 := spatial_label parent loc label fine site keep left right i0 hi0
  have hvb := (EuclidTreeCounting.proof v m parent loc hv (by omega) ht).1
  exact reserve_decay hv hm hvb r ρ T E U B
    (fun e => dist (site (label i0)) (fine (left e)))
    (fun e => dist (site (label i0)) (fine (right e))) hρ hr hT hE hU hB
    (fun e => hdist _ _ _ _ hx0
      (spatial_left parent loc label fine site keep left right e))
    (fun e => hdist _ _ _ _ hx0
      (spatial_right parent loc label fine site keep left right e))

private theorem sum_core {ι κ S : Type} [Fintype ι] [PseudoMetricSpace S]
    (d v m : ℕ) (hv : 2 ≤ v) (hm : 2 ≤ m) (parent : Fin v → Fin v)
    (loc : Fin m → Fin v) (label : Fin m → κ) (ht : EuclidTreeValid parent loc)
    (fine : ι → S) (site : κ → S) (keep : κ → Bool) (i0 : Fin m)
    (hi0 : keep (label i0) = true)
    (K : ι → ι → ℝ) (A : List κ → List ι → ℝ) (D : Fin v → ℝ)
    (extra : (EuclidTreeEdge v → ι) → (EuclidTreeEdge v → ι) → Fin v → ℝ)
    (r η H Q B : ℝ) (hr : 0 < r) (hre : r ≤ η) (hH : 0 ≤ H)
    (hK0 : ∀ x y, 0 ≤ K x y) (hA0 : ∀ J C, 0 ≤ A J C) (hD : ∀ k, 0 ≤ D k)
    (hK : ∀ x y, (d : ℝ)^2 * K x y ≤ H * Real.exp (-r * dist (fine x) (fine y)))
    (hextra : ∀ left right k, 0 ≤ extra left right k)
    (hB : ∀ left right, B ≤
      spatialCost (spatialArguments parent loc label fine site keep left right)
        (fine ∘ left) (fine ∘ right) + ∑ k, extra left right k)
    (hA : ∀ left right k,
      A (euclidTreeExternal loc label k) (euclidTreeInternal parent left right k) ≤
      D k * Real.exp (-η * (euclidDiameter
        (spatialArguments parent loc label fine site keep left right k) + extra left right k))) :
    let ρ := r / (4*m)
    (∀ x : S, ∑ y : ι, Real.exp (-ρ * dist x (fine y)) ≤ Q) →
    euclidTreeWeight d parent loc label K A ≤
      (H * Q^2)^(v-1) * (∏ k, D k) *
        Real.exp (-ρ * (euclidDiameter (((List.ofFn label).filter keep).map site) + B)) := by
  dsimp only
  intro hrow
  let ρ := r / (4*m : ℝ)
  have hρ : 0 ≤ ρ := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    positivity
  have hrρ : r = (4*m : ℝ)*ρ := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    dsimp [ρ]
    field_simp
  let U := euclidDiameter (((List.ofFn label).filter keep).map site)
  let f (y : ι) := Real.exp (-ρ * dist (site (label i0)) (fine y))
  let c := H^(v-1) * (∏ k, D k) * Real.exp (-ρ * (U+B))
  have hDprod : 0 ≤ ∏ k, D k := prod_nonneg (fun k _ => hD k)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have pointwise (left right : EuclidTreeEdge v → ι) :
      (∏ e, (d : ℝ)^2 * K (left e) (right e)) *
        (∏ k, A (euclidTreeExternal loc label k) (euclidTreeInternal parent left right k)) ≤
        c * ((∏ e, f (left e)) * ∏ e, f (right e)) := by
    let xs := spatialArguments parent loc label fine site keep left right
    let T := spatialCost xs (fine ∘ left) (fine ∘ right)
    let E := ∑ k, extra left right k
    have h : _ ≤ H^(v-1) * (∏ k, D k) * Real.exp (-r * (T+E)) :=
      weight_decay (fun e => (d : ℝ)^2 * K (left e) (right e))
        (fun k => A (euclidTreeExternal loc label k) (euclidTreeInternal parent left right k))
        D H r η (fun e => dist (fine (left e)) (fine (right e)))
        (fun k => euclidDiameter (xs k)) (extra left right) hre hH
        (fun e => mul_nonneg (sq_nonneg _) (hK0 _ _)) (fun _ => hA0 _ _)
        hD (fun k => diameter_nonneg (xs k)) (hextra left right)
        (fun e => hK (left e) (right e)) (hA left right)
    have hres : Real.exp (-r * (T+E)) ≤ Real.exp (-ρ * (U+B)) *
        (∏ e, f (left e)) * ∏ e, f (right e) :=
      metric_reserve hv hm parent loc label ht fine site keep i0 hi0 left right r ρ E B
        hρ hrρ (sum_nonneg (fun k _ => hextra left right k)) (hB left right)
    refine h.trans ((mul_le_mul_of_nonneg_left hres (by positivity)).trans_eq ?_)
    dsimp [c]
    ring
  calc
    euclidTreeWeight d parent loc label K A ≤
        ∑ left : EuclidTreeEdge v → ι, ∑ right : EuclidTreeEdge v → ι,
          c * ((∏ e, f (left e)) * ∏ e, f (right e)) :=
      sum_le_sum fun left _ => sum_le_sum fun right _ => pointwise left right
    _ = c * (∑ left : EuclidTreeEdge v → ι, ∑ right : EuclidTreeEdge v → ι,
          (∏ e, f (left e)) * ∏ e, f (right e)) := by simp only [mul_sum]
    _ ≤ c * (Q^2)^(v-1) := mul_le_mul_of_nonneg_left
      (radial_product_sum f Q (fun _ => Real.exp_nonneg _) (hrow (site (label i0)))) hc
    _ = _ := by
      change c * (Q^2)^(v-1) = (H * Q^2)^(v-1) * (∏ k, D k) *
        Real.exp (-ρ * (U+B))
      rw [mul_pow]
      dsimp [c]
      ring

private theorem unmarked : EuclidTreeSummation.Stmt := by
  intro ι κ S _ _ _ _ _ _ d v m γ a M η offset scale Q fine site
    hm hv hγ ha hM hη _ hs _ hcomp
  dsimp only
  intro hrow parent loc label ht A D hD hA0 hA
  let r := min η (euclidRate γ a M / scale)
  let H := (d : ℝ)^2 * (2/γ) * Real.exp (r * offset)
  obtain ⟨hr, hK⟩ := kernel_bound d γ a M η offset scale fine hγ ha hM hη hs hcomp
  let i0 : Fin m := ⟨0, by omega⟩
  have h := sum_core d v m hv hm parent loc label ht fine site (fun _ => true) i0 rfl
    (euclidKernel γ a M) A D (fun _ _ _ => 0) r η H Q 0 hr (min_le_left _ _)
    (by dsimp [H]; positivity) (fun x y => by unfold euclidKernel; positivity)
    hA0 hD hK (fun _ _ _ => le_rfl)
    (fun left right => by
      simp only [sum_const_zero, add_zero]
      exact spatialCost_nonneg _ _ _)
    (fun left right k => by
      simp only [spatialArguments, List.filter_true, add_zero]
      exact hA k _ _ (label_length loc label k)
        (degree_length parent loc label left right k)) hrow
  simpa only [List.filter_true, add_zero] using h

private theorem label_mark {κ : Type} {v m : ℕ} (loc : Fin m → Fin v)
    (label : Fin m → κ) (mark : κ) (iMark : Fin m)
    (hmark : ∀ i, label i = mark ↔ i = iMark) (k : Fin v) :
    mark ∈ euclidTreeExternal loc label k ↔ loc iMark = k := by
  unfold euclidTreeExternal
  constructor
  · intro h
    obtain ⟨i, hi, hm⟩ := List.mem_map.mp h
    have hloc := (mem_filter.mp (mem_toList.mp hi)).2
    rw [(hmark i).mp hm] at hloc
    exact hloc
  · intro hk
    exact List.mem_map.mpr ⟨iMark, by simp [hk], (hmark iMark).mpr rfl⟩

private theorem spatial_nonempty {ι κ S : Type} {v m : ℕ} (hv : 2 ≤ v)
    (parent : Fin v → Fin v) (loc : Fin m → Fin v) (label : Fin m → κ)
    (ht : EuclidTreeValid parent loc) (fine : ι → S) (site : κ → S) (keep : κ → Bool)
    (left right : EuclidTreeEdge v → ι) (k : Fin v) :
    ∃ x, x ∈ spatialArguments parent loc label fine site keep left right k := by
  by_cases hk : k.val = 0
  · let e : EuclidTreeEdge v := ⟨⟨1, by omega⟩, Nat.zero_lt_one⟩
    have hp := ht.2.1 e
    have he : parent e.1 = k := by
      apply Fin.ext
      change (parent e.1).val < 1 at hp
      omega
    refine ⟨fine (left e), ?_⟩
    rw [← he]
    exact spatial_left parent loc label fine site keep left right e
  · let e : EuclidTreeEdge v := ⟨k, by omega⟩
    exact ⟨fine (right e), spatial_right parent loc label fine site keep left right e⟩

private def markedExtra {ι κ S : Type} [DecidableEq κ] {v m : ℕ}
    (parent : Fin v → Fin v) (loc : Fin m → Fin v) (label : Fin m → κ)
    (fine : ι → S) (site : κ → S) (mark : κ) (q : S → ℝ)
    (left right : EuclidTreeEdge v → ι) (k : Fin v) : ℝ :=
  if mark ∈ euclidTreeExternal loc label k then
    (spatialArguments parent loc label fine site (fun k => k ≠ mark) left right k).foldl
      (fun u x => max u (q x)) 0
  else 0

private theorem markedExtra_nonneg {ι κ S : Type} [DecidableEq κ] {v m : ℕ}
    (parent : Fin v → Fin v) (loc : Fin m → Fin v) (label : Fin m → κ)
    (fine : ι → S) (site : κ → S) (mark : κ) (q : S → ℝ)
    (left right : EuclidTreeEdge v → ι) (k : Fin v) :
    0 ≤ markedExtra parent loc label fine site mark q left right k := by
  unfold markedExtra
  split
  · exact (foldMax_ge q _ 0).1
  · exact le_rfl

private theorem transmit_mark {ι κ S : Type} [DecidableEq κ] [PseudoMetricSpace S]
    {v m : ℕ} (hv : 2 ≤ v) (parent : Fin v → Fin v) (loc : Fin m → Fin v)
    (label : Fin m → κ) (ht : EuclidTreeValid parent loc)
    (fine : ι → S) (site : κ → S) (mark : κ) (q : S → ℝ)
    (hq : ∀ x y, |q x - q y| ≤ dist x y) (iMark i0 : Fin m)
    (hmark : ∀ i, label i = mark ↔ i = iMark) (hi0 : i0 ≠ iMark)
    (left right : EuclidTreeEdge v → ι) :
    let xs := spatialArguments parent loc label fine site (fun k => k ≠ mark) left right
    q (site (label i0)) ≤ spatialCost xs (fine ∘ left) (fine ∘ right) +
      ∑ k, markedExtra parent loc label fine site mark q left right k := by
  dsimp only
  let keep : κ → Bool := fun k => k ≠ mark
  let xs := spatialArguments parent loc label fine site keep left right
  let T := spatialCost xs (fine ∘ left) (fine ∘ right)
  let extra := markedExtra parent loc label fine site mark q left right
  have hi : keep (label i0) = true := by
    simp only [keep, decide_eq_true_eq]
    exact fun h => hi0 ((hmark i0).mp h)
  have hx0 := spatial_label parent loc label fine site keep left right i0 hi
  obtain ⟨z, hz⟩ := spatial_nonempty hv parent loc label ht fine site keep left right (loc iMark)
  have he : q z ≤ extra (loc iMark) := by
    have hm : mark ∈ euclidTreeExternal loc label (loc iMark) :=
      (label_mark loc label mark iMark hmark _).mpr rfl
    unfold extra markedExtra
    rw [ite_eq_left hm]
    exact (foldMax_ge q (xs (loc iMark)) 0).2 z hz
  have hdist : dist (site (label i0)) z ≤ T :=
    tree_dist_le parent xs (fine ∘ left) (fine ∘ right) ht.2.1
      (spatial_left parent loc label fine site keep left right)
      (spatial_right parent loc label fine site keep left right) _ _ hx0 hz
  have hs := single_le_sum (fun k _ =>
    markedExtra_nonneg parent loc label fine site mark q left right k) (mem_univ (loc iMark))
  change extra (loc iMark) ≤ ∑ k, extra k at hs
  have hq' := (abs_le.mp (hq (site (label i0)) z)).2
  change q (site (label i0)) ≤ T + ∑ k, extra k
  linarith

private theorem marked : EuclidMarkedTreeSummation.Stmt := by
  intro ι κ S _ _ _ _ _ _ d v m γ a M η offset scale Q fine site mark q
    hm hv hγ ha hM hη _ hs _ hcomp _ hq
  dsimp only
  intro hrow parent loc label ht iMark i0 hmark hi0 A D hD hA0 hA
  let r := min η (euclidRate γ a M / scale)
  let H := (d : ℝ)^2 * (2/γ) * Real.exp (r * offset)
  let keep : κ → Bool := fun k => k ≠ mark
  let extra := markedExtra parent loc label fine site mark q
  have hi : keep (label i0) = true := by
    simp only [keep, decide_eq_true_eq]
    exact fun h => hi0 ((hmark i0).mp h)
  obtain ⟨hr, hK⟩ := kernel_bound d γ a M η offset scale fine hγ ha hM hη hs hcomp
  exact sum_core d v m hv hm parent loc label ht fine site keep i0 hi
    (euclidKernel γ a M) A D extra r η H Q (q (site (label i0))) hr (min_le_left _ _)
    (by dsimp [H]; positivity) (fun x y => by unfold euclidKernel; positivity)
    hA0 hD hK (markedExtra_nonneg parent loc label fine site mark q)
    (transmit_mark hv parent loc label ht fine site mark q hq iMark i0 hmark hi0)
    (fun left right k => by
      exact hA k _ _ (label_length loc label k)
        (label_mark loc label mark iMark hmark k)
        (degree_length parent loc label left right k)) hrow

end

end EuclidTreeSums

theorem EuclidTreeSummation.proof : EuclidTreeSummation.Stmt := EuclidTreeSums.unmarked

theorem EuclidMarkedTreeSummation.proof : EuclidMarkedTreeSummation.Stmt := EuclidTreeSums.marked

end SigmaModel

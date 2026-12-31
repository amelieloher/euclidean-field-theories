module

public import YMFlow.M3.Proofs.Retained.CritV
public import YMFlow.M3.Proofs.Retained.Vtx4
public import YMFlow.Lib.Ward.Ward10

/-!
# x.retained, stage D9: multilinear maps along paths as contractions

A multilinear form `T_s` at vectors `Σ_i u_i(s) e_i`, as an element of `ℝ[s]/(s³)`, is the contraction (`cx`, `mv`, `pr`) of the coefficients of
`T_s(e_i, e_j, ...)` with those of `u`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.Lib.Ward VX

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι : Type} [Fintype ι] (e : ι → Y)

/-- The vector with the coordinates `u`. -/
def ve (u : ι → ℝ) : Y := ∑ i, u i • e i

/-- The coefficients of a family of vectors. -/
def jv (u : ℝ → ι → ℝ) : ι → T3 := fun i => tT fun s => u s i

/-- `C²` at `0`. -/
abbrev C2 (f : ℝ → ℝ) : Prop := ContDiffAt ℝ 2 f 0

variable {e}

theorem ve_map {T : Y → ℝ} (h : IsLinearMap ℝ T) (u : ι → ℝ) : T (ve e u) = ∑ i, u i * T (e i) := by
  have h1 : T (ve e u) = ∑ i, T (u i • e i) := map_sum h.mk' (fun i => u i • e i) Finset.univ
  rw [h1]
  exact Finset.sum_congr rfl fun i _ => (h.map_smul (u i) (e i)).trans (smul_eq_mul _ _)

theorem C2.sum' {κ : Type} [Fintype κ] {f : κ → ℝ → ℝ} (h : ∀ i, C2 (f i)) : C2 fun s => ∑ i, f i s := ContDiffAt.sum fun i _ => h i

theorem tT_fsum {κ : Type} [Fintype κ] {f : κ → ℝ → ℝ} (h : ∀ i, C2 (f i)) : tT (fun s => ∑ i, f i s) = ∑' i, tT (f i) := by
  rw [tT_sum _ _ h, tsum_fintype]

section One

variable {T : ℝ → Y → ℝ} (hl : ∀ s, IsLinearMap ℝ (T s)) (hT : ∀ i, C2 fun s => T s (e i)) {u : ℝ → ι → ℝ} (hu : ∀ i, C2 fun s => u s i)

include hl hT hu

/-- A linear form along a path. -/
theorem jet_lin : C2 (fun s => T s (ve e (u s))) ∧ tT (fun s => T s (ve e (u s))) = pr (fun i => tT fun s => T s (e i)) (jv u) := by
  have h1 : (fun s => T s (ve e (u s))) = fun s => ∑ i, T s (e i) * u s i := funext fun s => by
    rw [ve_map (hl s)]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h1]
  refine ⟨C2.sum' fun i => (hT i).mul (hu i), ?_⟩
  rw [tT_fsum fun i => (hT i).mul (hu i)]
  exact tsum_congr fun i => tT_mul (hT i) (hu i)

end One

/-- A bilinear form. -/
structure Bil (T : Y → Y → ℝ) : Prop where
  l1 : ∀ v, IsLinearMap ℝ fun u => T u v
  l2 : ∀ u, IsLinearMap ℝ (T u)

/-- A trilinear form. -/
structure Tri (T : Y → Y → Y → ℝ) : Prop where
  l1 : ∀ v w, IsLinearMap ℝ fun u => T u v w
  l2 : ∀ u, Bil (T u)

/-- A form of the fourth order. -/
structure Qua (T : Y → Y → Y → Y → ℝ) : Prop where
  l1 : ∀ v w z, IsLinearMap ℝ fun u => T u v w z
  l2 : ∀ u, Tri (T u)

section Two

variable {T : ℝ → Y → Y → ℝ} (hl : ∀ s, Bil (T s)) (hT : ∀ i j, C2 fun s => T s (e i) (e j)) {u w : ℝ → ι → ℝ}
  (hu : ∀ i, C2 fun s => u s i) (hw : ∀ i, C2 fun s => w s i)

include hl hT hu

/-- A bilinear form with one vector. -/
theorem jet_bil1 (b : ι) : C2 (fun s => T s (ve e (u s)) (e b)) ∧
    tT (fun s => T s (ve e (u s)) (e b)) = mv (fun b a => tT fun s => T s (e a) (e b)) (jv u) b :=
  jet_lin (T := fun s u => T s u (e b)) (fun s => (hl s).l1 _) (fun i => hT i b) hu

include hw

/-- **A bilinear form along paths.** -/
theorem jet_bil : tT (fun s => T s (ve e (u s)) (ve e (w s))) = pr (mv (fun b a => tT fun s => T s (e a) (e b)) (jv u)) (jv w) := by
  rw [(jet_lin (T := fun s => T s (ve e (u s))) (fun s => (hl s).l2 _) (fun j => (jet_bil1 hl hT hu j).1) hw).2]
  congr 1
  exact funext fun b => (jet_bil1 hl hT hu b).2

end Two

section Three

variable {T : ℝ → Y → Y → Y → ℝ} (hl : ∀ s, Tri (T s)) (hT : ∀ i j k, C2 fun s => T s (e i) (e j) (e k)) {u v w : ℝ → ι → ℝ}
  (hu : ∀ i, C2 fun s => u s i) (hv : ∀ i, C2 fun s => v s i) (hw : ∀ i, C2 fun s => w s i)

include hl hT hu

/-- A trilinear form with one vector. -/
theorem jet_tri1 (a b : ι) : C2 (fun s => T s (ve e (u s)) (e b) (e a)) ∧
    tT (fun s => T s (ve e (u s)) (e b) (e a)) = cx (jv u) (fun i a b => tT fun s => T s (e i) (e b) (e a)) a b := by
  have h1 : (fun s => T s (ve e (u s)) (e b) (e a)) = fun s => ∑ i, u s i * T s (e i) (e b) (e a) :=
    funext fun s => ve_map ((hl s).l1 _ _) _
  rw [h1]
  refine ⟨C2.sum' fun i => (hu i).mul (hT i b a), ?_⟩
  rw [tT_fsum fun i => (hu i).mul (hT i b a)]
  exact tsum_congr fun i => tT_mul (hu i) (hT i b a)

include hv

/-- A trilinear form with two vectors. -/
theorem jet_tri2 (a : ι) : C2 (fun s => T s (ve e (u s)) (ve e (v s)) (e a)) ∧
    tT (fun s => T s (ve e (u s)) (ve e (v s)) (e a)) = mv (cx (jv u) fun i a b => tT fun s => T s (e i) (e b) (e a)) (jv v) a := by
  have h := jet_bil1 (T := fun s => T s (ve e (u s))) (fun s => (hl s).l2 _) (fun i j => (jet_tri1 hl hT hu j i).1) hv a
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  exact funext fun a => funext fun b => (jet_tri1 hl hT hu a b).2

include hw

/-- **A trilinear form along paths.** -/
theorem jet_tri : tT (fun s => T s (ve e (u s)) (ve e (v s)) (ve e (w s))) =
    pr (mv (cx (jv u) fun i a b => tT fun s => T s (e i) (e b) (e a)) (jv v)) (jv w) := by
  rw [jet_bil (T := fun s => T s (ve e (u s))) (fun s => (hl s).l2 _) (fun i j => (jet_tri1 hl hT hu j i).1) hv hw]
  congr 2
  exact funext fun a => funext fun b => (jet_tri1 hl hT hu a b).2

end Three

section Four

variable {T : ℝ → Y → Y → Y → Y → ℝ} (hl : ∀ s, Qua (T s)) (hT : ∀ i j k l, C2 fun s => T s (e i) (e j) (e k) (e l)) {u v w z : ℝ → ι → ℝ}
  (hu : ∀ i, C2 fun s => u s i) (hv : ∀ i, C2 fun s => v s i) (hw : ∀ i, C2 fun s => w s i) (hz : ∀ i, C2 fun s => z s i)

include hl hT hu hv

/-- A form of the fourth order with two vectors. -/
theorem jet_qua2 (a b : ι) : C2 (fun s => T s (ve e (u s)) (ve e (v s)) (e b) (e a)) ∧
    tT (fun s => T s (ve e (u s)) (ve e (v s)) (e b) (e a)) =
      cx (ox (jv u) (jv v)) (fun p a b => tT fun s => T s (e p.1) (e p.2) (e b) (e a)) a b := by
  have h1 : (fun s => T s (ve e (u s)) (ve e (v s)) (e b) (e a)) = fun s => ∑ p : ι × ι, (u s p.1 * v s p.2) * T s (e p.1) (e p.2) (e b) (e a) :=
    funext fun s => by
      rw [ve_map ((hl s).l1 _ _ _), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ve_map (((hl s).l2 _).l1 _ _), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ p : ι × ι, C2 fun s => (u s p.1 * v s p.2) * T s (e p.1) (e p.2) (e b) (e a) := fun p => ((hu _).mul (hv _)).mul (hT _ _ _ _)
  rw [h1]
  refine ⟨C2.sum' h2, (tT_fsum h2).trans (tsum_congr fun p => ?_)⟩
  rw [tT_mul ((hu _).mul (hv _)) (hT _ _ _ _), tT_mul (hu _) (hv _)]
  rfl

include hw hz

/-- **A form of the fourth order along paths.** -/
theorem jet_qua : tT (fun s => T s (ve e (u s)) (ve e (v s)) (ve e (w s)) (ve e (z s))) =
    pr (mv (cx (ox (jv u) (jv v)) fun p a b => tT fun s => T s (e p.1) (e p.2) (e b) (e a)) (jv w)) (jv z) := by
  rw [jet_bil (T := fun s => T s (ve e (u s)) (ve e (v s))) (fun s => ((hl s).l2 _).l2 _) (fun i j => (jet_qua2 hl hT hu hv j i).1) hw hz]
  congr 2
  exact funext fun a => funext fun b => (jet_qua2 hl hT hu hv a b).2

end Four

/-! ## The derivatives are multilinear -/

section Der

open Cr

variable (F : Y → ℝ) (x : Y)

theorem lin_fd : IsLinearMap ℝ (fderiv ℝ F x) := ⟨map_add _, map_smul _⟩

theorem bil_D2 : Bil (D2 F x) where
  l1 v := ⟨fun a b => by simp [D2], fun c a => by simp [D2]⟩
  l2 u := ⟨fun a b => by simp [D2], fun c a => by simp [D2]⟩

theorem tri_D3 : Tri (D3 F x) where
  l1 v w := ⟨fun a b => by simp [D3], fun c a => by simp [D3]⟩
  l2 u := ⟨fun v => ⟨fun a b => by simp [D3], fun c a => by simp [D3]⟩, fun v => ⟨fun a b => by simp [D3], fun c a => by simp [D3]⟩⟩

theorem qua_D4 : Qua (D4 F x) where
  l1 v w z := ⟨fun a b => by simp [D4], fun c a => by simp [D4]⟩
  l2 u := ⟨fun v w => ⟨fun a b => by simp [D4], fun c a => by simp [D4]⟩, fun v =>
    ⟨fun w => ⟨fun a b => by simp [D4], fun c a => by simp [D4]⟩, fun w => ⟨fun a b => by simp [D4], fun c a => by simp [D4]⟩⟩⟩

end Der

end YMFlow.M3.Proofs.Retained

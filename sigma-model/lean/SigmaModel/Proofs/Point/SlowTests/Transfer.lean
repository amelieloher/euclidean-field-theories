module

public import SigmaModel.Proofs.Point.SlowTests.Cylinder
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Defs.Plane

/-! Transfer of continuous cylinder tests and their energies, L7392. -/

public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel.PointSlow

open ModelClosable

variable {ι κ : Type*} {n : ℕ}

private theorem val_congr (F : LocalFun ι n) {q p : Config ι n}
    (h : Set.EqOn q p (F.sites : Set ι)) : F.val q = F.val p := by
  apply congrArg F.toFun
  funext x
  rw [h x.2]

private theorem grad_congr (F : LocalFun ι n) {q p : Config ι n}
    (h : Set.EqOn q p (F.sites : Set ι)) (x : ι) :
    F.grad q x = F.grad p x := by
  classical
  by_cases hx : x ∈ F.sites
  · have hh : (fun y : F.sites => (q y : Amb n)) = fun y : F.sites => (p y : Amb n) :=
      funext fun y => congrArg Subtype.val (h y.2)
    ext i
    simp only [LocalFun.grad, WithLp.ofLp_toLp, h hx, LocalFun.ambGrad, hx, dite_true, hh]
  · rw [grad_off F _ hx, grad_off F _ hx]

/-- A cylinder energy depends continuously on its finite spin restriction. -/
noncomputable def energyTest (F : LocalFun ι n) (v : Sph n) : C(Config F.sites n, ℝ) := by
  classical
  let ext (q : Config F.sites n) : Config ι n :=
    fun x => if h : x ∈ F.sites then q ⟨x, h⟩ else v
  have he : Continuous ext := by
    apply continuous_pi
    intro x
    by_cases hx : x ∈ F.sites
    · simpa [ext, hx] using continuous_apply (⟨x, hx⟩ : F.sites)
    · simpa [ext, hx] using (continuous_const : Continuous (fun _ : Config F.sites n => v))
  exact ⟨fun q => ∑ x ∈ F.sites, ‖F.grad (ext q) x‖ ^ 2,
    continuous_finsetSum _ fun x _ => ((continuous_grad F x).comp he).norm.pow 2⟩

theorem energyTest_apply (F : LocalFun ι n) (v : Sph n) (q : Config ι n) :
    energyTest F v (fun x => q x) = ∑ x ∈ F.sites, ‖F.grad q x‖ ^ 2 := by
  classical
  unfold energyTest
  apply Finset.sum_congr rfl
  intro x _
  congr 2
  apply grad_congr
  intro y hy
  have hy' : y ∈ F.sites := hy
  simp [hy']

/-- Any cylinder on the target agreeing with a cylindrical pullback has its energy
given by the original cylinder's energy, when the map is injective on the support. -/
theorem energy_pull [Fintype κ] [DecidableEq κ] (F : LocalFun ι n) (G : LocalFun κ n)
    (e : ι → κ) (he : Set.InjOn e (F.sites : Set ι))
    (hs : G.sites ⊆ F.sites.image e) (b : ℂ)
    (hv : ∀ q, G.val q = F.val (q ∘ e) - b) (q : Config κ n) :
    (∑ x : κ, ‖G.grad q x‖ ^ 2) = ∑ x ∈ F.sites, ‖F.grad (q ∘ e) x‖ ^ 2 := by
  classical
  calc
    _ = ∑ x ∈ F.sites.image e, ‖G.grad q x‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ h
      simp [grad_off G q (fun hx => h (hs hx))]
    _ = ∑ x ∈ F.sites, ‖G.grad q (e x)‖ ^ 2 := Finset.sum_image he
    _ = _ := Finset.sum_congr rfl fun x hx => by rw [grad_pull F G e he b hv q x hx]

/-- Rotation invariance on a cylindrical pullback gives invariance on the original
cylinder, since each assignment on its finite support can be extended. -/
theorem invariant_pull (F : LocalFun ι n) (G : LocalFun κ n)
    (e : ι → κ) (he : Set.InjOn e (F.sites : Set ι)) (v : Sph n) (b : ℂ)
    (hv : ∀ q, G.val q = F.val (q ∘ e) - b)
    (hG : ∀ A q, G.val (rotConfig A q) = G.val q) :
    ∀ A q, F.val (rotConfig A q) = F.val q := by
  classical
  intro A q
  let e' : F.sites → κ := fun x => e x
  have he' : Function.Injective e' := fun x y h => Subtype.ext (he x.2 y.2 h)
  let p : Config κ n := Function.extend e' (fun x => q x) (fun _ => v)
  have hp : Set.EqOn (p ∘ e) q (F.sites : Set ι) :=
    fun x hx => he'.extend_apply (fun y => q y) (fun _ => v) ⟨x, hx⟩
  have hr : Set.EqOn (rotConfig A p ∘ e) (rotConfig A q) (F.sites : Set ι) :=
    fun x hx => congrArg (rotSpin A) (hp hx)
  have h := hG A p
  rw [hv, hv, val_congr F hr, val_congr F hp] at h
  exact sub_left_inj.mp h

theorem injOn_of_dist {R : ℕ} (S : Finset (Site 0 0))
    (h : ∀ x ∈ S, ∀ y ∈ S, siteDist (toTorus R x) (toTorus R y) = siteDist x y) :
    Set.InjOn (toTorus R) (S : Set (Site 0 0)) := by
  intro x hx y hy he
  apply (Bg.PathGeometry.dist_zero_iff x y).mp
  rw [← h x hx y hy, he]
  exact (Bg.PathGeometry.dist_zero_iff _ _).mpr rfl

end SigmaModel.PointSlow

import Native
import YM.Gauge.Chart
import Connected

/-!
Right-invariant frame dual to left increments. On a connected finite
lattice there is a uniform (volume-dependent) number of unit tangent
steps joining any two configurations.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Weak

open Filter Lattice Wilson RG
open scoped Matrix.Norms.Frobenius Topology

abbrev Tangent (G : Gauge) (m : Side) :=
  PiLp 2 (fun _ : Edge (Site m) => G.Color)

variable {G : Gauge} {m : Side}

def stepExp (A : Tangent G m) : Config G m := fun e => G.lieExp (A e)

@[simp] theorem step_zero : stepExp (0 : Tangent G m) = 1 := by
  funext e
  simp [stepExp]

@[fun_prop] theorem continuous_step : Continuous (stepExp (G:=G) (m:=m)) :=
  continuous_pi fun e => G.lieExp_cont.comp (PiLp.continuous_apply _ _ e)

theorem step_add (A : Tangent G m) (t s : ℝ) :
    stepExp ((t+s) • A) = stepExp (t • A) * stepExp (s • A) := by
  funext e
  apply G.mat_injective
  simp only [stepExp,PiLp.smul_apply,PiLp.add_apply,map_add,Pi.mul_apply,Gauge.mat_mul,Gauge.mat_lieExp,map_smul,add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl (G.colorMat (A e))).smul_left t).smul_right s)

theorem near (G : Gauge) (m : Side) :
    ∀ᶠ X : Config G m in 𝓝 1, ∃ A : Tangent G m, ‖A‖ ≤ 1 ∧ stepExp A=X := by
  let L (X : Config G m) : Tangent G m := WithLp.toLp 2 fun e => G.plog (G.mat (X e))
  have atone (e : Edge (Site m)) : Tendsto (fun X : Config G m => X e) (𝓝 1) (𝓝 1) :=
    (continuous_apply e).tendsto 1
  have lg (e : Edge (Site m)) : Tendsto (fun X : Config G m => G.plog (G.mat (X e))) (𝓝 1) (𝓝 0) := by
    have ht := (G.continuous_mat.tendsto 1).comp (atone e)
    rw [Gauge.mat_one] at ht
    simpa only [Gauge.plog_one,Function.comp_def] using G.plog_diff.continuousAt.tendsto.comp ht
  have lt : Tendsto L (𝓝 1) (𝓝 0) :=
    ((PiLp.continuous_toLp 2 (fun _ : Edge (Site m) => G.Color)).tendsto 0).comp
      (tendsto_pi_nhds.mpr lg)
  have he : ∀ᶠ X : Config G m in 𝓝 1, ∀ e, G.lieExp (G.plog (G.mat (X e))) = X e :=
    eventually_all.mpr fun e => (atone e).eventually G.plog_right
  have hn : Tendsto (fun X => ‖L X‖) (𝓝 1) (𝓝 0) := by simpa using lt.norm
  filter_upwards [hn.eventually_le_const zero_lt_one,he] with X hx h
  exact ⟨L X,hx,funext h⟩

def reach (G : Gauge) (m : Side) : ℕ → Set (Config G m)
  | 0 => {1}
  | j+1 => {U | ∃ A : Tangent G m, ‖A‖ ≤ 1 ∧ ∃ V ∈ reach G m j, stepExp A * V = U}

theorem finite_steps [PreconnectedSpace G.El] (m : Side) :
    ∃ k, ∀ U, U ∈ reach G m k := by
  let W := reach G m
  have mono : Monotone W := by
    apply monotone_nat_of_le_succ
    intro k U h
    exact ⟨0,by simp,U,h,by simp⟩
  have next (U : Config G m) (k) (hu : U ∈ W k) : U ∈ interior (W (k+1)) := by
    rw [mem_interior_iff_mem_nhds]
    have ht : Tendsto (fun X => X*U⁻¹) (𝓝 U) (𝓝 1) := by
      simpa using! (continuous_id.mul (continuous_const (y:=U⁻¹))).tendsto U
    filter_upwards [ht.eventually (near G m)] with X hx
    obtain ⟨A,hA,hX⟩ := hx
    exact ⟨A,hA,U,hu,by rw [hX,inv_mul_cancel_right]⟩
  have full : (⋃ k, W k) = Set.univ := by
    apply IsClopen.eq_univ _ ⟨1, Set.mem_iUnion.mpr ⟨0,Set.mem_singleton _⟩⟩
    constructor
    · rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
      intro U hU
      have ht : Tendsto (fun X => U*X⁻¹) (𝓝 U) (𝓝 1) := by
        simpa using! ((continuous_const (y:=U)).mul continuous_inv).tendsto U
      filter_upwards [ht.eventually (near G m)] with X hx
      obtain ⟨A,hA,hX⟩ := hx
      intro hx'
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx'
      exact hU (Set.mem_iUnion.mpr ⟨k+1,A,hA,X,hk,by rw [hX,inv_mul_cancel_right]⟩)
    · rw [isOpen_iff_mem_nhds]
      intro U hU
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hU
      exact mem_of_superset (mem_interior_iff_mem_nhds.mp (next U k hk)) (Set.subset_iUnion W _)
  have cover : Set.univ ⊆ ⋃ k, interior (W k) := by
    intro U _
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (show U ∈ ⋃ k, W k by rw [full]; trivial)
    exact Set.mem_iUnion.mpr ⟨k+1,next U k hk⟩
  have inc : Monotone (fun k => interior (W k)) := fun _ _ h => interior_mono (mono h)
  obtain ⟨k,hk⟩ := isCompact_univ.elim_directed_cover _ (fun _ => isOpen_interior) cover inc.directed_le
  exact ⟨k,fun U => interior_subset (hk (Set.mem_univ U))⟩

#print axioms finite_steps

end YM.HS.Weak

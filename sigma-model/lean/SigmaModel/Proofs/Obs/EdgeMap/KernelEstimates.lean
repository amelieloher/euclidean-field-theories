module

public import SigmaModel.Proofs.Obs.EdgeMap.ValueEstimates
public import SigmaModel.Proofs.Obs.EdgeMap.Pointwise

/-! Weighted row and column bounds from localized edge entries, L982. -/

public section

open scoped Matrix

namespace SigmaModel.ObsEdgeMap

open ObsFold

theorem BlockCovariant.diff {g : StepGrid} {K : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (h : BlockCovariant g K) (ds : List (Fin 2)) :
    BlockCovariant g (fun e f => latticeDiff ds (fun z => K (z,e.2) f) e.1) := by
  intro e f Z
  have he (z : Lattice) : K (g.mat *ᵥ Z+z,e.2) (edgeShift Z f) = K (z,e.2) f := by
    rw [add_comm]
    exact h (z,e.2) f Z
  have ht := PredictionArray.latticeDiff_translate ds
    (fun z => K (z,e.2) (edgeShift Z f)) e.1 (g.mat *ᵥ Z)
  simp only [he] at ht
  simpa only [edgeShift_apply,add_comm (g.mat *ᵥ Z) e.1] using ht.symm

/-- Restrict the rows of a kernel bound to an injectively parametrized subset. -/
theorem kernelLe_restrict_rows {X Y U : Type} {K : X → Y → ℝ} {d : X → Y → ℝ}
    {a r s : ℝ} (h : KernelLe d a K r s) (e : U → X) (he : Function.Injective e) :
    KernelLe (fun x y => d (e x) y) a (fun x y => K (e x) y) r s := by
  refine ⟨fun x => h.1 (e x),fun y => ?_⟩
  have hs := (h.2 y).1.comp_injective he
  refine ⟨hs,?_⟩
  exact (hs.tsum_le_tsum_of_inj e he (fun _ _ => by positivity)
    (fun _ => le_rfl) (h.2 y).1).trans (h.2 y).2

theorem ValueEstimate.kernel {g : StepGrid} (hg : g.IsLawful) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) {K : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (h : ValueEstimate g K (2*a) M) (hc : BlockCovariant g K) :
    let W := Real.exp a*∑' z : Lattice, Real.exp (-a*euclNorm z)
    KernelLe (fun e f => g.centreDist e.1 f.1/g.side) a K (2*M*W)
      ((g.side : ℝ)^2*2*(2*M*W)) := by
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using coarse_kernel_of_pointwise hg ha hM K h hc

theorem ValueEstimate.absBound {g : StepGrid} (hg : g.IsLawful) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) {K : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (h : ValueEstimate g K a M) (hc : BlockCovariant g K) : AbsBound K := by
  have he : ValueEstimate g K (2*(a/2)) M := by
    rw [show 2*(a/2) = a by ring]
    exact h
  have hk := he.kernel hg (a := a/2) (half_pos ha) hM hc
  exact AbsBound.of_weighted (half_pos ha).le
    (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hk

private theorem scaled_column_le {L M W : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (j : ℕ) (hj : j ≤ 1) :
    L^2*2*(2*(M/L^(j+1))*W) ≤ 4*M*W*L := by
  have hs : 0 < L := by linarith
  have hd : j=0 ∨ j=1 := by omega
  rcases hd with rfl|rfl
  · simp only [zero_add,pow_one]
    field_simp
    ring_nf
    rfl
  · norm_num
    have heq : L^2*2*(2*(M/L^2)*W) = 4*M*W := by field_simp; ring
    rw [heq]
    exact le_mul_of_one_le_right (by positivity) hL

theorem MapEstimate.kernel {g : StepGrid} (hg : g.IsLawful) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) {K : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (h : MapEstimate g K (2*a) M) (hc : BlockCovariant g K) :
    EdgeMapBound g K a (4*M*(Real.exp a*∑' z : Lattice, Real.exp (-a*euclNorm z))) := by
  let W := Real.exp a*∑' z : Lattice, Real.exp (-a*euclNorm z)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hL : (1:ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  intro ds hds i
  let J (e f : EdgeOf Lattice) := latticeDiff ds (fun z => K (z,e.2) f) e.1
  have hb : ValueEstimate g J (2*a) (M/(g.side : ℝ)^(ds.length+1)) :=
    fun e f => h ds hds e.1 e.2 f
  have hk : KernelLe (fun e f : EdgeOf Lattice => g.centreDist e.1 f.1/g.side) a J
      (2*(M/(g.side : ℝ)^(ds.length+1))*W)
      ((g.side : ℝ)^2*2*(2*(M/(g.side : ℝ)^(ds.length+1))*W)) :=
    hb.kernel hg ha (by positivity) (hc.diff ds)
  let e (x : Lattice) : EdgeOf Lattice := (x,i)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  have hr := kernelLe_restrict_rows hk e he
  have hrow : 2*(M/(g.side : ℝ)^(ds.length+1))*W ≤
      4*M*W/(g.side : ℝ)^(1+ds.length) := by
    rw [add_comm 1 ds.length]
    calc
      _ = (2*M*W)/(g.side : ℝ)^(ds.length+1) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hM) hW)
        (by positivity)
  exact kernelLe_mono (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
    le_rfl hrow (scaled_column_le hL hM hW ds.length hds) hr

end SigmaModel.ObsEdgeMap


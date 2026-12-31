module

public import SigmaModel.Proofs.Obs.EdgeMap.StreamMass
public import SigmaModel.Proofs.Obs.EdgeMap.Bounds

/-! First moments of shifted kernels, for the principal cancellation L965–L973. -/

public section

namespace SigmaModel.ObsEdgeMap

/-- Uniform absolute moment bounds justify the first moment of a mixture of
translated lattice profiles. -/
theorem shifted_moment_product {I : Type} (K : I → Lattice → ℝ) (v : I → ℝ)
    (t : I → Lattice) (μ : Fin 2) {R S : ℝ}
    (hK : ∀ i, Summable (fun x => |K i x|) ∧ (∑' x, |K i x|) ≤ R)
    (hKm : ∀ i, Summable (fun x => |(x μ : ℝ)*K i x|) ∧
      (∑' x, |(x μ : ℝ)*K i x|) ≤ S)
    (hv : Summable (fun i => |v i|)) (hvm : Summable (fun i => |(t i μ : ℝ)*v i|)) :
    (∑' x : Lattice, (x μ : ℝ)*(∑' i, K i (x-t i)*v i)) =
      ∑' i, v i * ((∑' x : Lattice, (x μ : ℝ)*K i x) +
        (t i μ : ℝ)*(∑' x, K i x)) := by
  let w (i : I) (x : Lattice) := (x μ : ℝ)*K i (x-t i)*v i
  let e (i : I) := Equiv.addRight (t i)
  let m (i : I) (x : Lattice) :=
    |(x μ : ℝ)*K i x| * |v i| + |K i x| * |(t i μ : ℝ)*v i|
  have hm (i : I) : Summable (m i) :=
    ((hKm i).1.mul_right _).add ((hK i).1.mul_right _)
  have hw (i : I) (x : Lattice) : |w i (e i x)| ≤ m i x := by
    change |((x+t i) μ : ℝ)*K i (x+t i-t i)*v i| ≤ _
    rw [add_sub_cancel_right, Pi.add_apply, Int.cast_add, add_mul, add_mul]
    exact (abs_add_le _ _).trans_eq (by simp only [m, abs_mul]; ring)
  have hrow (i : I) : Summable (fun x => |w i x|) ∧
      (∑' x, |w i x|) ≤ S * |v i| + R * |(t i μ : ℝ)*v i| := by
    have hh := (hm i).of_nonneg_of_le (fun _ => abs_nonneg _) (hw i)
    refine ⟨(e i).summable_iff.mp hh, ?_⟩
    rw [← (e i).tsum_eq (fun x => |w i x|)]
    refine (hh.tsum_le_tsum (hw i) (hm i)).trans ?_
    simp only [m, ((hKm i).1.mul_right _).tsum_add ((hK i).1.mul_right _), tsum_mul_right]
    exact add_le_add (mul_le_mul_of_nonneg_right (hKm i).2 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hK i).2 (abs_nonneg _))
  have hpair : Summable (fun p : I × Lattice => |w p.1 p.2|) :=
    (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun i => (hrow i).1, ((hv.mul_left S).add (hvm.mul_left R)).of_nonneg_of_le
        (fun i => tsum_nonneg (fun _ => abs_nonneg _)) (fun i => (hrow i).2)⟩
  have hs : Summable (Function.uncurry w) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs, Function.uncurry] using hpair
  have heq (i : I) : (∑' x, w i x) = v i * ((∑' x : Lattice, (x μ : ℝ)*K i x) +
      (t i μ : ℝ)*(∑' x, K i x)) := by
    rw [← (e i).tsum_eq (w i)]
    have he' (x : Lattice) : w i (e i x) =
        ((x μ : ℝ)*K i x+(t i μ : ℝ)*K i x)*v i := by
      change ((x+t i) μ : ℝ)*K i (x+t i-t i)*v i = _
      rw [add_sub_cancel_right, Pi.add_apply, Int.cast_add, add_mul]
    simp only [he', tsum_mul_right]
    have hk : Summable (K i) := by
      apply Summable.of_norm
      simpa only [Real.norm_eq_abs] using (hK i).1
    have hkm : Summable (fun x => (x μ : ℝ)*K i x) := by
      apply Summable.of_norm
      simpa only [Real.norm_eq_abs] using (hKm i).1
    rw [hkm.tsum_add (hk.mul_left _), tsum_mul_left, mul_comm]
  calc
    _ = ∑' x, ∑' i, w i x := by
      apply tsum_congr
      intro x
      rw [← tsum_mul_left]
      apply tsum_congr
      intro i
      dsimp [w]; ring
    _ = ∑' i, ∑' x, w i x := hs.tsum_comm
    _ = _ := tsum_congr heq

/-- A sum indexed by a finite tag and an infinite index is absolutely summable
when each tagged section is absolutely summable. -/
theorem summable_finite_sections {I J : Type} [Fintype I] (f : I × J → ℝ)
    (h : ∀ i, Summable (fun j => f (i,j))) : Summable f := by
  apply Summable.of_norm
  exact (summable_prod_of_nonneg (fun p => norm_nonneg (f p))).mpr
    ⟨fun i => (h i).norm, Summable.of_finite⟩

/-- Regroup a mixture whose coefficients depend on a finite tag. -/
theorem tagged_moment_regroup {I J : Type} [Fintype I] (f r : I × J → ℝ)
    (hf : Summable f) (hr : Summable r) (m n : I → ℝ) :
    (∑' p : I × J, (m p.1*f p+n p.1*r p)) =
      ∑ i, (m i*(∑' j, f (i,j))+n i*(∑' j, r (i,j))) := by
  have hs (i : I) : Summable (fun j => f (i,j)) :=
    hf.comp_injective (i := fun j => (i,j)) (fun _ _ h => congrArg Prod.snd h)
  have ht (i : I) : Summable (fun j => r (i,j)) :=
    hr.comp_injective (i := fun j => (i,j)) (fun _ _ h => congrArg Prod.snd h)
  let w (p : I × J) : ℝ := m p.1*f p+n p.1*r p
  have hsec (i : I) : Summable (fun j : J => w (i,j)) :=
    ((hs i).mul_left (m i)).add ((ht i).mul_left (n i))
  have hw : Summable w := summable_finite_sections w hsec
  change (∑' p : I × J, w p) = _
  rw [hw.tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  change (∑' j : J, (m i*f (i,j)+n i*r (i,j))) = _
  rw [((hs i).mul_left (m i)).tsum_add ((ht i).mul_left (n i)), tsum_mul_left, tsum_mul_left]

/-- The moment formula for translated profiles with a finite orientation label. -/
theorem tagged_shifted_moment (k : Fin 2 → Lattice → ℝ) (v : EdgeOf Lattice → ℝ)
    (t : Lattice → Lattice) (μ : Fin 2)
    (hk : ∀ i, Summable (fun x => |k i x|))
    (hkm : ∀ i, Summable (fun x => |(x μ : ℝ)*k i x|))
    (hv : Summable (fun e => |v e|))
    (hvm : Summable (fun e => |(t e.1 μ : ℝ)*v e|)) :
    (∑' x : Lattice, (x μ : ℝ)*(∑' e : EdgeOf Lattice, k e.2 (x-t e.1)*v e)) =
      ∑ i, ((∑' x : Lattice, (x μ : ℝ)*k i x)*(∑' Y, v (Y,i)) +
        (∑' x, k i x)*(∑' Y : Lattice, (t Y μ : ℝ)*v (Y,i))) := by
  let R := ∑ i, ∑' x, |k i x|
  let S := ∑ i, ∑' x : Lattice, |(x μ : ℝ)*k i x|
  have hR (i : Fin 2) : (∑' x, |k i x|) ≤ R :=
    Finset.single_le_sum (f := fun i => ∑' x, |k i x|)
      (fun _ _ => tsum_nonneg (fun _ => abs_nonneg _)) (Finset.mem_univ i)
  have hS (i : Fin 2) : (∑' x : Lattice, |(x μ : ℝ)*k i x|) ≤ S :=
    Finset.single_le_sum (f := fun i => ∑' x : Lattice, |(x μ : ℝ)*k i x|)
      (fun _ _ => tsum_nonneg (fun _ => abs_nonneg _)) (Finset.mem_univ i)
  let e := Equiv.prodComm (Fin 2) Lattice
  let m (i : Fin 2) := ∑' x : Lattice, (x μ : ℝ)*k i x
  let n (i : Fin 2) := ∑' x : Lattice, k i x
  let f (p : Fin 2 × Lattice) := v (e p)
  let r (p : Fin 2 × Lattice) := (t p.2 μ : ℝ)*v (e p)
  have hf : Summable f := by
    apply Summable.of_norm
    simpa only [f, Real.norm_eq_abs, Function.comp_def] using hv.comp_injective e.injective
  have hr : Summable r := by
    apply Summable.of_norm
    simp only [Real.norm_eq_abs, r]
    change Summable (fun p : Fin 2 × Lattice => |(t (e p).1 μ : ℝ)*v (e p)|)
    exact hvm.comp_injective e.injective
  rw [@shifted_moment_product (EdgeOf Lattice) (fun f => k f.2) v (fun f => t f.1)
    μ R S (fun f => ⟨hk f.2, hR f.2⟩) (fun f => ⟨hkm f.2,hS f.2⟩) hv hvm]
  change (∑' p : EdgeOf Lattice, v p*(m p.2+(t p.1 μ : ℝ)*n p.2)) = _
  rw [← e.tsum_eq]
  calc
    _ = ∑' p : Fin 2 × Lattice, (m p.1*f p+n p.1*r p) := by
      apply tsum_congr
      intro p
      rcases p with ⟨i,Y⟩
      change v (Y,i)*(m i+(t Y μ : ℝ)*n i) =
        m i*v (Y,i)+n i*((t Y μ : ℝ)*v (Y,i))
      ring
    _ = _ := tagged_moment_regroup f r hf hr m n

end SigmaModel.ObsEdgeMap

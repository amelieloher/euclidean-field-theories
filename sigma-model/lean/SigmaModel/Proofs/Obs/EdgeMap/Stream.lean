module

public import SigmaModel.Proofs.Bg.Kernels.Division.StripDivision
public import SigmaModel.Defs.Obs.Edges

/-!
# Stream functions for the edge map

The real-space version of the curl division in L970–L973 and L6720–L6725.
-/

public section

namespace SigmaModel.ObsEdgeMap

/-- For an absolutely summable divergence-free field on the square lattice, the flux
across each horizontal line is zero. -/
theorem horizontal_flux_zero (u v : ℤ → ℤ → ℝ)
    (hu : Summable (fun p : ℤ × ℤ => |u p.1 p.2|))
    (hv : Summable (fun p : ℤ × ℤ => |v p.1 p.2|))
    (hdiv : ∀ i j, u (i - 1) j - u i j + v i (j - 1) - v i j = 0) :
    ∀ j, (∑' i : ℤ, v i j) = 0 := by
  have hu' (j : ℤ) : Summable (fun i : ℤ => u i j) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs, Function.comp_def] using
      hu.comp_injective (i := fun i : ℤ => (i, j)) (fun _ _ h => congrArg Prod.fst h)
  have hv' (j : ℤ) : Summable (fun i : ℤ => v i j) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs, Function.comp_def] using
      hv.comp_injective (i := fun i : ℤ => (i, j)) (fun _ _ h => congrArg Prod.fst h)
  let flux (j : ℤ) := ∑' i : ℤ, v i j
  have hstep (j : ℤ) : flux (j - 1) = flux j := by
    have hs : Summable (fun i : ℤ => u (i - 1) j) :=
      (hu' j).comp_injective (i := fun i : ℤ => i - 1) (fun i k h => by
        change i - 1 = k - 1 at h
        omega)
    have he := (Equiv.addRight (-1 : ℤ)).tsum_eq (fun i : ℤ => u i j)
    change (∑' i : ℤ, u (i - 1) j) = _ at he
    have hz : (∑' i : ℤ, (u (i - 1) j - u i j + v i (j - 1) - v i j)) = 0 :=
      by simp only [hdiv, tsum_zero]
    rw [((hs.sub (hu' j)).add (hv' (j - 1))).tsum_sub (hv' j),
      (hs.sub (hu' j)).tsum_add (hv' (j - 1)), hs.tsum_sub (hu' j), he] at hz
    dsimp [flux]
    linarith
  have heven (j : ℤ) : flux j = flux 0 := by
    induction j using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      have h := hstep (n + 1)
      rw [add_sub_cancel_right] at h
      exact h.symm.trans ih
    | pred n ih =>
      exact (hstep (-(n : ℤ))).trans ih
  have hsa : Summable (fun j : ℤ => ∑' i : ℤ, |v i j|) := by
    have h := hv.comp_injective (i := fun p : ℤ × ℤ => (p.2, p.1))
      (Equiv.prodComm ℤ ℤ).injective
    exact ((summable_prod_of_nonneg (f := fun p : ℤ × ℤ => |v p.2 p.1|)
      (fun _ => abs_nonneg _)).mp h).2
  have hsf : Summable (fun j : ℤ => |flux j|) :=
    hsa.of_nonneg_of_le (fun _ => abs_nonneg _) fun j => by
      simpa only [flux, Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hv' j).norm
  have hz : flux 0 = 0 := by
    have h : Summable (fun _ : ℤ => |flux 0|) := hsf.congr (fun j => congrArg abs (heven j))
    exact abs_eq_zero.mp ((summable_const_iff _).mp h)
  intro j
  exact (heven j).trans hz

/-- Exponential decay about a real centre is summable over the lattice. -/
theorem summable_center_exp {a : ℝ} (ha : 0 < a) (c : Fin 2 → ℝ) :
    Summable (fun x : Lattice => Real.exp (-a * ∑ i, |(x i : ℝ) - c i|)) := by
  let f (n : ℤ) := Real.exp (-a * |(n : ℝ)|)
  have hn : Summable (fun n : ℕ => Real.exp (-a * n)) :=
    by simpa only [mul_comm] using
      (Real.summable_exp_nat_mul_iff (a := -a)).mpr (neg_neg_of_pos ha)
  have hf : Summable f := summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa [f] using hn, by simpa [f] using hn⟩
  have h (i : Fin 2) : Summable (fun n : ℤ => Real.exp (-a * |(n : ℝ) - c i|)) := by
    refine (hf.mul_left (Real.exp (a * |c i|))).of_nonneg_of_le
      (fun _ => (Real.exp_pos _).le) fun n => ?_
    rw [show Real.exp (a * |c i|) * f n =
      Real.exp (a * |c i| - a * |(n : ℝ)|) by simp [f, ← Real.exp_add, sub_eq_add_neg]]
    apply Real.exp_le_exp.mpr
    have ht : |(n : ℝ)| ≤ |(n : ℝ) - c i| + |c i| := by
      simpa using abs_add_le ((n : ℝ) - c i) (c i)
    nlinarith only [mul_le_mul_of_nonneg_left ht ha.le]
  have hp := (h 0).mul_of_nonneg (h 1) (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)
  have hh := (finTwoArrowEquiv ℤ).summable_iff.mpr hp
  simpa [Function.comp_def, finTwoArrowEquiv, Fin.sum_univ_two, mul_add, Real.exp_add] using hh

/-- A summable field with zero difference in one direction vanishes. -/
theorem eq_zero_of_backward_invariant (f : Lattice → ℝ) (hf : Summable f) (μ : Fin 2)
    (h : ∀ x, f (x - unitStep μ) = f x) : f = 0 := by
  funext x
  let e (n : ℤ) : Lattice := x + Pi.single μ n
  have hi : Function.Injective e := by
    intro k l hkl
    have he := congrFun hkl μ
    simpa [e] using he
  have hs := hf.comp_injective hi
  have he (n : ℤ) : e (n - 1) = e n - unitStep μ := by
    simp only [e, unitStep, Pi.single_sub]
    abel
  have hc (n : ℤ) : f (e n) = f (e 0) := by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      have hh := h (e ((n : ℤ) + 1))
      rw [← he, add_sub_cancel_right, ih] at hh
      exact hh.symm
    | pred n ih =>
      rw [he, h, ih]
  have hconst : Summable (fun _ : ℤ => f (e 0)) :=
    hs.congr (fun n => hc n)
  have hz := (summable_const_iff _).mp hconst
  simpa [e] using hz

private theorem lattice_flux_zero (u v : Lattice → ℝ)
    (hu : Summable (fun x => |u x|)) (hv : Summable (fun x => |v x|))
    (hdiv : ∀ x, u (x - unitStep 0) - u x + v (x - unitStep 1) - v x = 0)
    (x : Lattice) : (∑' n : ℤ, v (x + Pi.single 0 n)) = 0 := by
  let e := finTwoArrowEquiv ℤ
  have h (i j : ℤ) : e.symm (i, j) = ![i, j] := rfl
  have hu' : Summable (fun p : ℤ × ℤ => |u ![p.1, p.2]|) := by
    simpa only [Function.comp_def, h] using e.symm.summable_iff.mpr hu
  have hv' : Summable (fun p : ℤ × ℤ => |v ![p.1, p.2]|) := by
    simpa only [Function.comp_def, h] using e.symm.summable_iff.mpr hv
  have hd (i j : ℤ) :
      u ![i - 1, j] - u ![i, j] + v ![i, j - 1] - v ![i, j] = 0 := by
    have h0 : ![i, j] - unitStep 0 = ![i - 1, j] := by
      funext k; fin_cases k <;> simp [unitStep]
    have h1 : ![i, j] - unitStep 1 = ![i, j - 1] := by
      funext k; fin_cases k <;> simp [unitStep]
    simpa only [h0, h1] using hdiv ![i, j]
  have hz := horizontal_flux_zero (fun i j => u ![i, j]) (fun i j => v ![i, j])
    hu' hv' hd (x 1)
  rw [← (Equiv.addLeft (x 0)).tsum_eq (fun i : ℤ => v ![i, x 1])] at hz
  refine (tsum_congr fun n => congrArg v ?_).trans hz
  funext k
  fin_cases k <;> simp [Equiv.addLeft]

/-- A decaying divergence-free field is a decaying discrete curl. The only loss is
one geometric line sum and one unit translation. -/
theorem stream_exists {a S : ℝ} (ha : 0 < a) (hS : 0 ≤ S) (c : Fin 2 → ℝ)
    (u v : Lattice → ℝ)
    (hu : ∀ x, |u x| ≤ S * Real.exp (-a * ∑ i, |(x i : ℝ) - c i|))
    (hv : ∀ x, |v x| ≤ S * Real.exp (-a * ∑ i, |(x i : ℝ) - c i|))
    (hdiv : ∀ x, u (x - unitStep 0) - u x + v (x - unitStep 1) - v x = 0) :
    ∃ G : Lattice → ℝ,
      (∀ x, G x - G (x - unitStep 1) = u x) ∧
      (∀ x, G (x - unitStep 0) - G x = v x) ∧
      ∀ x, |G x| ≤ S * (1 - Real.exp (-a))⁻¹ * Real.exp a *
        Real.exp (-a * ∑ i, |(x i : ℝ) - c i|) := by
  let size (x : Lattice) := ∑ i, |(x i : ℝ) - c i|
  have hE := summable_center_exp ha c
  have hsu : Summable (fun x => |u x|) :=
    (hE.mul_left S).of_nonneg_of_le (fun _ => abs_nonneg _) hu
  have hsv : Summable (fun x => |v x|) :=
    (hE.mul_left S).of_nonneg_of_le (fun _ => abs_nonneg _) hv
  have hvan := lattice_flux_zero u v hsu hsv hdiv
  obtain ⟨J, hJ, hJb⟩ := Bg.KernelLineDivision.proof ℝ a S ha hS 0 c v
    (fun x => by simpa only [Real.norm_eq_abs] using hv x) hvan
  let G (x : Lattice) := -J (x + unitStep 0)
  have hG0 (x : Lattice) : G (x - unitStep 0) - G x = v x := by
    dsimp only [G]
    rw [sub_add_cancel]
    have h := hJ x
    change J (x + unitStep 0) - J x = v x at h
    linarith
  have hJsum : Summable J := by
    apply Summable.of_norm
    exact (hE.mul_left (S * (1 - Real.exp (-a))⁻¹)).of_nonneg_of_le
      (fun _ => norm_nonneg _) hJb
  have hGsum : Summable G := by
    exact (hJsum.comp_injective (i := fun x : Lattice => x + unitStep 0)
      (fun _ _ h => add_right_cancel h)).neg
  let w (x : Lattice) := G x - G (x - unitStep 1) - u x
  have hws : Summable w :=
    (hGsum.sub (hGsum.comp_injective (i := fun x : Lattice => x - unitStep 1)
      (fun _ _ h => sub_left_inj.mp h))).sub (by
        apply Summable.of_norm
        simpa only [Real.norm_eq_abs] using hsu)
  have hw0 (x : Lattice) : w (x - unitStep 0) = w x := by
    dsimp only [w]
    have he : x - unitStep 0 - unitStep 1 = x - unitStep 1 - unitStep 0 := by abel
    rw [he]
    linarith only [hG0 x, hG0 (x - unitStep 1), hdiv x]
  have hw := eq_zero_of_backward_invariant w hws 0 hw0
  refine ⟨G, fun x => ?_, hG0, fun x => ?_⟩
  · have hh := congrFun hw x
    change G x - G (x - unitStep 1) - u x = 0 at hh
    linarith
  · have hh : size x ≤ size (x + unitStep 0) + 1 := by
      simp only [size, Fin.sum_univ_two, Pi.add_apply, unitStep, Pi.single_eq_same]
      have h0 : (Pi.single (0 : Fin 2) (1 : ℤ) : Lattice) 1 = 0 := by simp
      rw [h0, add_zero, Int.cast_add, Int.cast_one]
      have h := abs_sub ((x 0 : ℝ) + 1 - c 0) 1
      have h' : |(x 0 : ℝ) - c 0| ≤ |(x 0 : ℝ) + 1 - c 0| + 1 := by
        simpa only [sub_zero, abs_one, show (x 0 : ℝ) + 1 - c 0 - 1 =
          (x 0 : ℝ) - c 0 by ring] using h
      linarith
    have hpos : 0 ≤ S * (1 - Real.exp (-a))⁻¹ := by
      have : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
      positivity
    change |-(J (x + unitStep 0))| ≤ _
    rw [abs_neg]
    refine (hJb (x + unitStep 0)).trans ?_
    change S * (1 - Real.exp (-a))⁻¹ * Real.exp (-a * size (x + unitStep 0)) ≤ _
    rw [mul_assoc (S * _), ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hpos
    change -a * size (x + unitStep 0) ≤ a + -a * size x
    nlinarith only [mul_le_mul_of_nonneg_left hh ha.le]

/-- The literal right-tail sum selects the stream function, independently of its decay budget. -/
@[expose] noncomputable def stream (v : Lattice → ℝ) (x : Lattice) : ℝ :=
  ∑' n : ℕ, v (x + Pi.single 0 ((n : ℤ) + 1))

/-- Every summable potential of the backward difference is the right-tail sum. -/
theorem stream_eq_of_summable (G v : Lattice → ℝ) (hG : Summable G)
    (h : ∀ x, G (x - unitStep 0) - G x = v x) : stream v = G := by
  funext x
  let e (n : ℕ) : Lattice := x + Pi.single 0 (n : ℤ)
  have hi : Function.Injective e := by
    intro m n hm
    have he := congrFun hm 0
    simp only [e, Pi.add_apply, Pi.single_eq_same, add_right_inj] at he
    exact_mod_cast he
  have hs : Summable (fun n => G (e n)) := hG.comp_injective hi
  have hss : Summable (fun n => G (e (n + 1))) := (summable_nat_add_iff 1).mpr hs
  have hv (n : ℕ) : v (e (n + 1)) = G (e n) - G (e (n + 1)) := by
    have he : e (n + 1) - unitStep 0 = e n := by
      simp only [e, unitStep, Nat.cast_add, Nat.cast_one, Pi.single_add]
      abel
    rw [← h, he]
  unfold stream
  change ∑' n : ℕ, v (e (n + 1)) = G x
  simp_rw [hv]
  rw [hs.tsum_sub hss, hs.tsum_eq_zero_add]
  simp [e]

/-- The literal stream function has the curl identities and the exponential estimate. -/
theorem stream_spec {a S : ℝ} (ha : 0 < a) (hS : 0 ≤ S) (c : Fin 2 → ℝ)
    (u v : Lattice → ℝ)
    (hu : ∀ x, |u x| ≤ S * Real.exp (-a * ∑ i, |(x i : ℝ) - c i|))
    (hv : ∀ x, |v x| ≤ S * Real.exp (-a * ∑ i, |(x i : ℝ) - c i|))
    (hdiv : ∀ x, u (x - unitStep 0) - u x + v (x - unitStep 1) - v x = 0) :
    (∀ x, stream v x - stream v (x - unitStep 1) = u x) ∧
    (∀ x, stream v (x - unitStep 0) - stream v x = v x) ∧
    ∀ x, |stream v x| ≤ S * (1 - Real.exp (-a))⁻¹ * Real.exp a *
      Real.exp (-a * ∑ i, |(x i : ℝ) - c i|) := by
  obtain ⟨G, hG1, hG0, hGb⟩ := stream_exists ha hS c u v hu hv hdiv
  have hs : Summable G := by
    apply Summable.of_norm
    exact ((summable_center_exp ha c).mul_left
      (S * (1 - Real.exp (-a))⁻¹ * Real.exp a)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun x => by simpa only [Real.norm_eq_abs] using hGb x)
  rw [stream_eq_of_summable G v hs hG0]
  exact ⟨hG1, hG0, hGb⟩

end SigmaModel.ObsEdgeMap

module

public import SigmaModel.Statements.Bg.Kernels.Periodization
import Mathlib.Tactic.Abel

/-!
`KernelPeriodization` proves the product identity used at L782 and L1011.
`KernelPeriodizationBound` proves the weighted estimate used at L2781 and L3439.
-/

public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg

private theorem fold_bound {A B R : Type} [NormedAddCommGroup R]
    (q : A → B) (K : A → R) (f : A → ℝ) (w : B → ℝ)
    (hf : Summable f) (hK : Summable (fun x => ‖K x‖))
    (hw : ∀ y, 0 ≤ w y) (hle : ∀ x, w (q x) * ‖K x‖ ≤ f x) :
    (Summable fun y => w y * ‖∑' x : {x // q x = y}, K x‖) ∧
      (∑' y, w y * ‖∑' x : {x // q x = y}, K x‖) ≤ ∑' x, f x := by
  have hsum : HasSum (fun y => ∑' x : {x // q x = y}, f x) (∑' x, f x) :=
    hf.hasSum.tsum_fiberwise q
  have hdom (y : B) : w y * ‖∑' x : {x // q x = y}, K x‖ ≤
      ∑' x : {x // q x = y}, f x := by
    have hn := hK.subtype (fun x => q x = y)
    calc
      _ ≤ w y * (∑' x : {x // q x = y}, ‖K x‖) :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) (hw y)
      _ ≤ _ := by
        rw [← tsum_mul_left]
        exact (hn.mul_left (w y)).tsum_le_tsum
          (fun x => by simpa only [x.property] using hle x) (hf.subtype _)
  have ho := hsum.summable.of_nonneg_of_le (fun y => mul_nonneg (hw y) (norm_nonneg _)) hdom
  exact ⟨ho, (ho.tsum_le_tsum hdom hsum.summable).trans_eq hsum.tsum_eq⟩

private def cell_fiber_equiv {A Z G : Type} (q : Z → G) (b : A × G) :
    {p : A × Z // (p.1, q p.2) = b} ≃ {z : Z // q z = b.2} where
  toFun p := ⟨p.val.2, congrArg Prod.snd p.property⟩
  invFun z := ⟨(b.1, z.val), Prod.ext rfl z.property⟩
  left_inv p := Subtype.ext (Prod.ext (congrArg Prod.fst p.property).symm rfl)
  right_inv _ := Subtype.ext rfl

private theorem fold_cells {A Z G R : Type} [NormedAddCommGroup R]
    (q : Z → G) (K : A × Z → R) (d : A × Z → ℝ) (d' : A × G → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hd : ∀ p, 0 ≤ d p) (hd' : ∀ p : A × Z, d' (p.1, q p.2) ≤ d p)
    (hf : Summable (fun p => Real.exp (a * d p) * ‖K p‖)) :
    (∀ b : A × G, Summable fun z : {z // q z = b.2} => ‖K (b.1, z)‖) ∧
      Summable (fun b : A × G => Real.exp (a * d' b) *
        ‖∑' z : {z // q z = b.2}, K (b.1, z)‖) ∧
      (∑' b : A × G, Real.exp (a * d' b) * ‖∑' z : {z // q z = b.2}, K (b.1, z)‖)
        ≤ ∑' p, Real.exp (a * d p) * ‖K p‖ := by
  let Q := fun p : A × Z => (p.1, q p.2)
  have hK : Summable (fun p => ‖K p‖) := hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd p)))
  have h := fold_bound Q K (fun p => Real.exp (a * d p) * ‖K p‖)
    (fun b => Real.exp (a * d' b)) hf hK (fun b => (Real.exp_pos (a * d' b)).le)
    (fun p => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hd' p) ha)) (norm_nonneg _))
  have he (b : A × G) : (∑' p : {p // Q p = b}, K p) =
      ∑' z : {z // q z = b.2}, K (b.1, z) :=
    ((cell_fiber_equiv q b).symm.tsum_eq (fun p => K p)).symm
  refine ⟨fun b => ?_, ?_⟩
  · exact (cell_fiber_equiv q b).symm.summable_iff.mpr (hK.subtype (fun p => Q p = b))
  · simpa only [he] using h

theorem KernelPeriodizationBound.proof : KernelPeriodizationBound.Stmt := by
  intro ι κ Z G R _ _ _ _ _ q K d d' a r c ha hd hd' hK
  have hrow (i : ι) := fold_cells q (fun p : κ × Z => K i p.1 p.2)
    (fun p => d i p.1 p.2) (fun p => d' i p.1 p.2) a ha
    (fun p => hd i p.1 p.2) (fun p => hd' i p.1 p.2)
    (by simpa only [sub_zero] using (hK.1 (i, 0)).1)
  have hrow_le (i : ι) :
      (∑' b : κ × G, Real.exp (a * d' i b.1 b.2) *
        ‖∑' z : {z // q z = b.2}, K i b.1 z‖) ≤ r :=
    (hrow i).2.2.trans (by simpa only [sub_zero] using (hK.1 (i, 0)).2)
  have hcol (j : κ) :
      Summable (fun p : ι × Z => Real.exp (a * d p.1 j p.2) * ‖K p.1 j p.2‖) ∧
      (∑' p : ι × Z, Real.exp (a * d p.1 j p.2) * ‖K p.1 j p.2‖) ≤ c := by
    let e := Equiv.prodCongr (Equiv.refl ι) (Equiv.neg Z)
    have h := hK.2 (j, 0)
    rw [← e.tsum_eq] at h
    refine ⟨?_, ?_⟩
    · have hs := e.summable_iff.mpr h.1
      change Summable (fun p : ι × Z => Real.exp (a * d p.1 j (0 - -p.2)) *
        ‖K p.1 j (0 - -p.2)‖) at hs
      simpa only [zero_sub, neg_neg] using hs
    · simpa [e] using h.2
  have hfoldCol (j : κ) := fold_cells q (fun p : ι × Z => K p.1 j p.2)
    (fun p => d p.1 j p.2) (fun p => d' p.1 j p.2) a ha
    (fun p => hd p.1 j p.2) (fun p => hd' p.1 j p.2) (hcol j).1
  refine ⟨fun x y => (hrow x.1).1 (y.1, y.2 - x.2), ?_, ?_⟩
  · intro x
    let e : κ × G ≃ κ × G := Equiv.prodCongr (Equiv.refl κ) (Equiv.subRight x.2)
    exact ⟨e.summable_iff.mpr (hrow x.1).2.1, (e.tsum_eq _).trans_le (hrow_le x.1)⟩
  · intro y
    let e : ι × G ≃ ι × G := Equiv.prodCongr (Equiv.refl ι) (Equiv.subLeft y.2)
    exact ⟨e.summable_iff.mpr (hfoldCol y.1).2.1,
      (e.tsum_eq _).trans_le ((hfoldCol y.1).2.2.trans (hcol y.1).2)⟩

private theorem tsum_over_fibers {A B R : Type} [NormedAddCommGroup R] [CompleteSpace R]
    (q : A → B) (F : A → R) (hF : Summable fun p => ‖F p‖) :
    (∑' b, ∑' p : {p // q p = b}, F p) = ∑' p, F p := by
  exact (hF.of_norm.hasSum.tsum_fiberwise q).tsum_eq

private theorem summable_bulk_products {κ Z R : Type} [Fintype κ] [NormedRing R]
    (K J : κ → Z → R) (hK : ∀ k, Summable (fun u => ‖K k u‖))
    (hJ : ∀ k, Summable (fun v => ‖J k v‖)) :
    Summable (fun p : κ × (Z × Z) => ‖K p.1 p.2.1 * J p.1 p.2.2‖) := by
  have h (k : κ) : Summable (fun p : Z × Z => ‖K k p.1‖ * ‖J k p.2‖) :=
    (hK k).mul_of_nonneg (hJ k) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hb : Summable (fun p : κ × (Z × Z) => ‖K p.1 p.2.1‖ * ‖J p.1 p.2.2‖) := by
    refine (summable_prod_of_nonneg
      (f := fun p : κ × (Z × Z) => ‖K p.1 p.2.1‖ * ‖J p.1 p.2.2‖)
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 ⟨h, ?_⟩
    exact (hasSum_fintype _).summable
  exact hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_mul_le _ _)

private def output_fiber_equiv {κ Z : Type} [AddCommGroup Z] (z : Z) :
    {p : κ × (Z × Z) // p.2.1 + p.2.2 = z} ≃ κ × Z where
  toFun p := (p.val.1, p.val.2.1)
  invFun p := ⟨(p.1, p.2, z - p.2), by dsimp; abel⟩
  left_inv p := by
    apply Subtype.ext
    obtain ⟨⟨k, u, v⟩, hp⟩ := p
    change u + v = z at hp
    simp [← hp]
  right_inv _ := rfl

private def restricted_output_fiber_equiv {κ Z G : Type} [AddCommGroup Z]
    (q : Z → G) (t : G) (z : {z // q z = t}) :
    {p : {p : κ × (Z × Z) // q (p.2.1 + p.2.2) = t} // p.val.2.1 + p.val.2.2 = z.val} ≃
      {p : κ × (Z × Z) // p.2.1 + p.2.2 = z.val} where
  toFun p := ⟨p.val.val, p.property⟩
  invFun p := ⟨⟨p.val, (congrArg q p.property).trans z.property⟩, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def middle_fiber_equiv {κ Z G : Type} [AddCommGroup Z] [AddCommGroup G]
    (q : Z →+ G) (s t : G) (m : κ × G) :
    {p : {p : κ × (Z × Z) // q (p.2.1 + p.2.2) = t - s} //
      (p.val.1, q p.val.2.1 + s) = m} ≃
      {u : Z // q u = m.2 - s} × {v : Z // q v = t - m.2} where
  toFun p := by
    have hu : q p.val.val.2.1 + s = m.2 := congrArg Prod.snd p.property
    have hv := p.val.property
    rw [map_add] at hv
    exact (⟨p.val.val.2.1, by rw [← hu]; abel⟩,
      ⟨p.val.val.2.2, by
        calc
          _ = (q p.val.val.2.1 + q p.val.val.2.2) + s - (q p.val.val.2.1 + s) := by abel
          _ = _ := by rw [hv, hu, sub_add_cancel]⟩)
  invFun p := ⟨⟨(m.1, p.1, p.2), by
    change q (p.1.val + p.2.val) = t - s
    rw [map_add, p.1.property, p.2.property]
    abel⟩, Prod.ext rfl (by
      change q p.1.val + s = m.2
      rw [p.1.property, sub_add_cancel])⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (congrArg Prod.fst p.property).symm rfl
  right_inv _ := rfl

private theorem cell_product_summable {κ Z R : Type} [AddCommGroup Z] [NormedRing R]
    (K J : κ → Z → R)
    (h : Summable (fun p : κ × (Z × Z) => ‖K p.1 p.2.1 * J p.1 p.2.2‖)) :
    (∀ z, Summable (fun p : κ × Z => ‖K p.1 p.2 * J p.1 (z - p.2)‖)) ∧
      Summable (fun z => ‖∑' p : κ × Z, K p.1 p.2 * J p.1 (z - p.2)‖) := by
  let S := fun p : κ × (Z × Z) => p.2.1 + p.2.2
  let F := fun p : κ × (Z × Z) => K p.1 p.2.1 * J p.1 p.2.2
  have hf (z : Z) :
      (∑' p : {p // S p = z}, F p) = ∑' p : κ × Z, K p.1 p.2 * J p.1 (z - p.2) :=
    ((output_fiber_equiv (κ := κ) z).symm.tsum_eq (fun p => F p)).symm
  refine ⟨fun z => ?_, ?_⟩
  · let e := (output_fiber_equiv (κ := κ) z).symm
    have hsub : Summable (fun p : {p // S p = z} => ‖F p‖) := h.subtype (fun p => S p = z)
    have hr := (Equiv.summable_iff (f := fun p : {p // S p = z} => ‖F p‖) e).mpr hsub
    change Summable (fun p : κ × Z => ‖F (p.1, p.2, z - p.2)‖) at hr
    exact hr
  · have hnorm : Summable (fun p => ‖F p‖) := h
    have hb : Summable (fun z : Z => ∑' p : {p // S p = z}, ‖F p‖) :=
      (hnorm.hasSum.tsum_fiberwise S).summable
    have hs : Summable (fun z : Z => ‖∑' p : {p // S p = z}, F p‖) :=
      hb.of_nonneg_of_le (fun _ => norm_nonneg _) fun z =>
        norm_tsum_le_tsum_norm (hnorm.subtype (fun p => S p = z))
    simpa only [hf] using hs

private theorem product_of_fiber_sums {U V R : Type} [NormedRing R] [CompleteSpace R]
    (F : U → R) (J : V → R)
    (hF : Summable (fun u => ‖F u‖)) (hJ : Summable (fun v => ‖J v‖)) :
    (∑' p : U × V, F p.1 * J p.2) = (∑' u, F u) * (∑' v, J v) := by
  have hb : Summable (fun p : U × V => ‖F p.1‖ * ‖J p.2‖) :=
    hF.mul_of_nonneg hJ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hn : Summable (fun p : U × V => ‖F p.1 * J p.2‖) :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => norm_mul_le (F p.1) (J p.2))
  calc
    _ = ∑' u, ∑' v, F u * J v := hn.of_norm.tsum_prod
    _ = ∑' u, F u * (∑' v, J v) := tsum_congr (fun u => hJ.of_norm.tsum_mul_left (F u))
    _ = _ := hF.of_norm.tsum_mul_right (∑' v, J v)

private theorem periodized_product_entry {κ Z G R : Type} [AddCommGroup Z] [AddCommGroup G]
    [NormedRing R] [CompleteSpace R] (q : Z →+ G) (s t : G)
    (K J : κ → Z → R) (hK : ∀ k, Summable (fun u => ‖K k u‖))
    (hJ : ∀ k, Summable (fun v => ‖J k v‖))
    (h : Summable (fun p : κ × (Z × Z) => ‖K p.1 p.2.1 * J p.1 p.2.2‖)) :
    (∑' z : {z : Z // q z = t - s}, ∑' p : κ × Z, K p.1 p.2 * J p.1 (z - p.2)) =
      ∑' m : κ × G, (∑' u : {u : Z // q u = m.2 - s}, K m.1 u) *
        (∑' v : {v : Z // q v = t - m.2}, J m.1 v) := by
  let A := {p : κ × (Z × Z) // q (p.2.1 + p.2.2) = t - s}
  let F := fun p : A => K p.val.1 p.val.2.1 * J p.val.1 p.val.2.2
  let S : A → {z : Z // q z = t - s} := fun p => ⟨p.val.2.1 + p.val.2.2, p.property⟩
  let M : A → κ × G := fun p => (p.val.1, q p.val.2.1 + s)
  have hF : Summable (fun p => ‖F p‖) := h.subtype _
  have left_sum (z : {z : Z // q z = t - s}) :
      (∑' p : {p // S p = z}, F p) = ∑' p : κ × Z, K p.1 p.2 * J p.1 (z - p.2) := by
    let e₁ : {p // S p = z} ≃ {p : A // p.val.2.1 + p.val.2.2 = z.val} :=
      Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
    let e := (e₁.trans (restricted_output_fiber_equiv (κ := κ) q (t - s) z)).trans
      (output_fiber_equiv (κ := κ) z.val)
    exact (e.symm.tsum_eq (fun p => F p)).symm
  have right_sum (m : κ × G) :
      (∑' p : {p // M p = m}, F p) = (∑' u : {u : Z // q u = m.2 - s}, K m.1 u) *
        (∑' v : {v : Z // q v = t - m.2}, J m.1 v) := by
    let e := middle_fiber_equiv q s t m
    refine (e.symm.tsum_eq (fun p => F p)).symm.trans ?_
    exact product_of_fiber_sums _ _ ((hK m.1).subtype _) ((hJ m.1).subtype _)
  simpa only [left_sum, right_sum] using
    (tsum_over_fibers S F hF).trans (tsum_over_fibers M F hF).symm

theorem KernelPeriodization.proof : KernelPeriodization.Stmt := by
  intro ι κ η Z G R _ _ _ _ _ _ _ _ q K J hK hJ
  have hbulk (i : ι) (j : η) :=
    summable_bulk_products (K i) (fun k => J k j) (hK i) (fun k => hJ k j)
  have hcell (i : ι) (j : η) := cell_product_summable (K i) (fun k => J k j) (hbulk i j)
  refine ⟨fun x y => (hK x.1 y.1).subtype _, fun x y => (hJ x.1 y.1).subtype _,
    fun i j => (hcell i j).1, fun i j => (hcell i j).2, ?_⟩
  ext x y
  have hentry := periodized_product_entry q x.2 y.2 (K x.1) (fun k => J k y.1)
    (hK x.1) (fun k => hJ k y.1) (hbulk x.1 y.1)
  refine hentry.trans ?_
  rw [tsum_fintype, Matrix.mul_apply]
  rfl

end SigmaModel.Bg

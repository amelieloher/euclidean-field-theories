module

public import YMFlow.M3.Proofs.FieldEnergyS.LocV
public import YMFlow.M3.Proofs.FieldEnergyS.VertB

/-!
# l.fieldenergy, clause 1: the bounds `VB` of the vertex of `-log|det(𝔨_*𝒟(A))|`

The kernels `𝒩(φ,i)` and `𝒟_B(i,φ)` are uniformly localised (`locU_nz`, `locU_dder`: up to the point of `i` there are
finitely many functions `𝒟_B(i,φ)`). In a trace term the factor `kk` is centred at the link of the block `σ⁻¹(kk)`
and decays in the distance of `φ_kk` from it; `φ_{kk+1}` sits at an end of that link, so the product decays in the
length of the labels (`locU_term`). The trace has boundedly many terms, and the insertion of `Ã^{(1)}` costs a
polynomial factor (`vbf_logdet`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical Topology
open Filter

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ}

/-- Change of all the data of `LocU` pointwise. -/
theorem LocU.congr3 {Λ : Type} {F F' : Λ → Field ℤ (Lie N) → ℝ} {y y' : Λ → Pt ℤ} {E E' : Λ → ℝ} {n : ℕ}
    (h : LocU F y E n) (hF : ∀ i B, F i B = F' i B) (hy : ∀ i, y i = y' i) (hE : ∀ i, E i = E' i) :
    LocU F' y' E' n := by
  obtain rfl : F = F' := funext fun i => funext fun B => hF i B
  obtain rfl : y = y' := funext hy
  obtain rfl : E = E' := funext hE
  exact h

/-! ## The kernels -/

/-- A vector of the basis, or zero. -/
def ob (o : Option (LieIdx N)) : Lie N := o.elim 0 (lieBasis N)

theorem gaugeDerivD_eq_gK (ψ : Pt ℤ → Lie N) (Y : Lie N) (e : Link ℤ) (B A : Field ℤ (Lie N)) :
    inner ℝ Y (gaugeDerivD (expField B) A ψ e) = gK (ψ e.1) (ψ e.tgt) Y (A e, B e) := rfl

theorem dker_fin (i : FLab N) (φ : GLab N) : ∃ ou ov : Option (LieIdx N), ∀ B A : Field ℤ (Lie N),
    gaugeDKer (expField B) A i φ = gK (ob ou) (ob ov) (lieBasis N i.2) (A i.1, B i.1) := by
  obtain ⟨ψ, hψ, h⟩ : ∃ ψ : Pt ℤ → Lie N, (∀ x, ∃ o : Option (LieIdx N), ψ x = ob o) ∧
      ∀ B A : Field ℤ (Lie N), gaugeDKer (expField B) A i φ =
        inner ℝ (lieBasis N i.2) (gaugeDerivD (expField B) A ψ i.1) := by
    refine ⟨_, ?_, fun _ _ => rfl⟩
    intro x
    by_cases hx : x = φ.1
    · subst hx; exact ⟨some φ.2, by simp [Pi.single, Function.update, ob]⟩
    · exact ⟨none, by simp [Pi.single, Function.update, ob, hx]⟩
  obtain ⟨ou, hu⟩ := hψ i.1.1
  obtain ⟨ov, hv⟩ := hψ i.1.tgt
  refine ⟨ou, ov, fun B A => ?_⟩
  rw [h, gaugeDerivD_eq_gK, hu, hv]

theorem contDiffAt_iter_gK (u v Y : Lie N) {l : ℕ} (w : Fin l → Lie N × Lie N) (n : ℕ) :
    ContDiffAt ℝ n (fun β : Lie N => iteratedFDeriv ℝ l (gK u v Y) (0, β) w) 0 := by
  have h2 : ContDiffAt ℝ n (iteratedFDeriv ℝ l (gK u v Y)) ((0 : Lie N), (0 : Lie N)) :=
    (contDiffAt_gK u v _ (n + l)).iteratedFDeriv_right (by exact_mod_cast le_rfl)
  have h3 := ContDiffAt.comp (g := iteratedFDeriv ℝ l (gK u v Y)) (f := fun β : Lie N => ((0 : Lie N), β))
    (0 : Lie N) h2 (contDiffAt_const.prodMk contDiffAt_id)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => Lie N × Lie N) ℝ w).contDiff.contDiffAt.comp
    (0 : Lie N) h3

/-- **`𝒟_B(i,φ)`, uniformly in the labels.** -/
theorem locU_dder (l n : ℕ) : LocU (fun (p : (Fin l → FLab N) × FLab N × GLab N) B =>
    gaugeDDerivZ (expField B) p.1 p.2.1 p.2.2) (fun p => p.2.1.1.1) (fun _ => 0) n := by
  choose ou ov hK using dker_fin (N := N)
  have h := LocU.link (Λ := (Fin l → FLab N) × FLab N × GLab N) (n := n)
    (Hf := fun (s : (Option (LieIdx N) × Option (LieIdx N) × LieIdx N) × (Fin l → Option (LieIdx N))) β =>
      iteratedFDeriv ℝ l (gK (ob s.1.1) (ob s.1.2.1) (lieBasis N s.1.2.2)) (0, β) fun r => (ob (s.2 r), 0))
    (fun s => contDiffAt_iter_gK _ _ _ _ n)
    (fun p => ((ou p.2.1 p.2.2, ov p.2.1 p.2.2, p.2.1.2),
      fun r => if (p.1 r).1 = p.2.1.1 then some (p.1 r).2 else none)) (fun p => p.2.1.1)
  refine h.congr fun p B => ?_
  rw [gaugeDDerivZ_eq' (hK p.2.1 p.2.2) p.1 B]
  have hw : (fun r => if (p.1 r).1 = p.2.1.1 then lieBasis N (p.1 r).2 else 0) =
      fun r => ob (if (p.1 r).1 = p.2.1.1 then some (p.1 r).2 else none) := by
    funext r; split_ifs <;> rfl
  rw [hw]
  exact (iter_partial (contDiffAt_gK_at _ _ _ (B p.2.1.1) l) _).symm

section Nz

variable {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}
variable (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b)) (hG : IsGaugeCondOn coarse tg δ c C G)
  (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ0 : 0 < δ)
include hb htg hG hN hc H hδ0

/-- **`𝒩(φ,i)`, uniformly in the labels.** -/
theorem locU_nz (n : ℕ) : LocU (fun (p : GLab N × FLab N) B => gaugeNZ tg G b (expField B) p.1 p.2)
    (fun p => p.1.1) (fun p => (pdist p.1.1 p.2.1.1 : ℝ)) n := by
  choose K hK0 hK using fun m => nz_dD hG hN hδ0.le hc hb htg H hδ0 m
  have hS : 0 ≤ ∑ m ∈ Finset.range (n + 1), K m := Finset.sum_nonneg fun m _ => hK0 m
  refine ⟨fun p _ es Ys => contDiffAt_nz hb htg hG hc H (by omega) hδ0 es Ys p.1 p.2 n,
    ∑ m ∈ Finset.range (n + 1), K m, rt c n / 2, rt c n, hS, half_pos (rt_pos hc n), rt_pos hc n,
    fun a _ haa p l hl => ?_⟩
  refine (hK l.length p.1 p.2 l rfl).trans ?_
  have hra : rt c n ≤ c / (l.length + 1) / (l.length + 1) := rt_anti hc.le hl
  have hd : (0 : ℝ) ≤ pdist p.1.1 p.2.1.1 := Nat.cast_nonneg _
  refine mul_le_mul (mul_le_mul (Finset.single_le_sum (f := K) (fun m _ => hK0 m)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hl))) (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right (by linarith) hd))) (Real.exp_pos _).le hS)
    (YMFlow.Lib.Critical.prod_map_le _ (wt_nonneg _ _) (wt_mono (haa.trans hra) _))
    (YMFlow.Lib.Critical.prod_map_nonneg _ (wt_nonneg _ _)) (mul_nonneg hS (Real.exp_pos _).le)

/-- **A factor of a trace term**, centred at the link of its block. -/
theorem locU_factor {d m : ℕ} {σ : Fin d → Fin m} (hσ : Function.Surjective σ) (kk : Fin m) (n : ℕ) :
    LocU (fun (p : (Fin d → FLab N) × (Fin m → GLab N)) B => logDetFactor tg G b (expField B) p.1 σ p.2 kk)
      (fun p => (rep p.1 hσ kk).1.1) (fun p => (pdist (p.2 kk).1 (rep p.1 hσ kk).1.1 : ℝ)) n := by
  have h1 := (locU_nz hb htg hG hN hc H hδ0 n).move (y' := fun p => p.2.1.1) (c₀ := 0) (c₁ := 1) le_rfl zero_le_one
    (fun _ => Nat.cast_nonneg _) (fun p => by rw [YMFlow.Lib.LatticeSym.pdist_comm' p.2.1.1]; simp)
  have hm : ∀ q : {q : ((Fin d → FLab N) × (Fin m → GLab N)) × FLab N // q.2 ∈ linkLabs (rep q.1.1 hσ kk).1},
      q.1.2.1 = (rep q.1.1.1 hσ kk).1 := fun q => Finset.mem_singleton.1 (Finset.mem_product.1 q.2).1
  have h2 := (h1.reindex fun q : {q : ((Fin d → FLab N) × (Fin m → GLab N)) × FLab N //
      q.2 ∈ linkLabs (rep q.1.1 hσ kk).1} => (q.1.1.2 kk, q.1.2)).mul
    ((locU_dder (N := N) _ n).reindex fun q : {q : ((Fin d → FLab N) × (Fin m → GLab N)) × FLab N //
      q.2 ∈ linkLabs (rep q.1.1 hσ kk).1} =>
      ((fun r => q.1.1.1 (fiberEnum σ kk r)), q.1.2, q.1.1.2 (finRotate m kk)))
    (fun _ => Nat.cast_nonneg _) (fun _ => le_rfl)
  have h3 := LocU.sum (S := fun p : (Fin d → FLab N) × (Fin m → GLab N) => linkLabs (rep p.1 hσ kk).1)
    (M := Fintype.card (LieIdx N)) (fun p => by simp [linkLabs])
    (F := fun p i B => gaugeNZ tg G b (expField B) (p.2 kk) i *
      gaugeDDerivZ (expField B) (fun r => p.1 (fiberEnum σ kk r)) i (p.2 (finRotate m kk)))
    (y := fun p => (rep p.1 hσ kk).1.1) (E := fun p => (pdist (p.2 kk).1 (rep p.1 hσ kk).1.1 : ℝ))
    (h2.congr3 (fun _ _ => rfl) (fun q => by rw [hm q]) (fun q => by rw [hm q, add_zero]))
  exact h3.congr fun p B => (logDetFactor_eq_sum p.1 hσ p.2 kk B).symm

end Nz

/-! ## The chain of a trace -/

/-- The distances along a cycle of points `x_kk`, `z_{kk+1}` with `|z_{kk+1} - x_kk| ≤ 1`. -/
theorem chain_le {m : ℕ} (h0 : 0 < m) (x z : Fin m → Pt ℤ) (h : ∀ kk, pdist (z (finRotate m kk)) (x kk) ≤ 1) :
    ∀ (j : ℕ) (hj : j < m), (pdist (x ⟨0, h0⟩) (x ⟨j, hj⟩) : ℝ) ≤ j * (1 + ∑ kk, (pdist (z kk) (x kk) : ℝ)) := by
  have hS : 0 ≤ ∑ kk, (pdist (z kk) (x kk) : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  intro j
  induction j with
  | zero => intro hj; rw [YMFlow.Lib.LatticeSym.pdist_self']; simp
  | succ j ih =>
    intro hj
    have h1 := ih (Nat.lt_of_succ_lt hj)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hr : finRotate (m' + 1) ⟨j, Nat.lt_of_succ_lt hj⟩ = ⟨j + 1, hj⟩ := finRotate_of_lt (by omega)
    have h2 := h ⟨j, Nat.lt_of_succ_lt hj⟩
    rw [hr, YMFlow.Lib.LatticeSym.pdist_comm'] at h2
    have h2' : (pdist (x ⟨j, Nat.lt_of_succ_lt hj⟩) (z ⟨j + 1, hj⟩) : ℝ) ≤ 1 := by exact_mod_cast h2
    have h3 : (pdist (z ⟨j + 1, hj⟩) (x ⟨j + 1, hj⟩) : ℝ) ≤ ∑ kk, (pdist (z kk) (x kk) : ℝ) :=
      Finset.single_le_sum (f := fun kk : Fin (m' + 1) => (pdist (z kk) (x kk) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_univ (⟨j + 1, hj⟩ : Fin (m' + 1)))
    have h4 := pdist_tri (x ⟨0, h0⟩) (x ⟨j, Nat.lt_of_succ_lt hj⟩) (x ⟨j + 1, hj⟩)
    have h5 := pdist_tri (x ⟨j, Nat.lt_of_succ_lt hj⟩) (z ⟨j + 1, hj⟩) (x ⟨j + 1, hj⟩)
    push_cast
    linarith

/-- The distance of two points of the cycle. -/
theorem chain_le' {m : ℕ} (x z : Fin m → Pt ℤ) (h : ∀ kk, pdist (z (finRotate m kk)) (x kk) ≤ 1) (i j : Fin m) :
    (pdist (x i) (x j) : ℝ) ≤ 2 * m + 2 * m * ∑ kk, (pdist (z kk) (x kk) : ℝ) := by
  have h0 : 0 < m := i.pos
  have hS : 0 ≤ ∑ kk, (pdist (z kk) (x kk) : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h1 := chain_le h0 x z h i.1 i.2
  have h2 := chain_le h0 x z h j.1 j.2
  have h3 := pdist_tri (x i) (x ⟨0, h0⟩) (x j)
  rw [YMFlow.Lib.LatticeSym.pdist_comm' (x i) (x ⟨0, h0⟩)] at h3
  have hi : (i.1 : ℝ) ≤ m := by exact_mod_cast i.2.le
  have hj : (j.1 : ℝ) ≤ m := by exact_mod_cast j.2.le
  have hi' := mul_le_mul_of_nonneg_right hi (by linarith : 0 ≤ 1 + ∑ kk, (pdist (z kk) (x kk) : ℝ))
  have hj' := mul_le_mul_of_nonneg_right hj (by linarith : 0 ≤ 1 + ∑ kk, (pdist (z kk) (x kk) : ℝ))
  simp only [Fin.eta] at h1 h2
  linarith

/-- The labels at which a trace term can be nonzero. -/
def TrOK {d m : ℕ} {σ : Fin d → Fin m} (hσ : Function.Surjective σ)
    (p : (Fin d → FLab N) × (Fin m → GLab N)) : Prop :=
  p.2 ∈ traceSet p.1 hσ ∧ ∀ r, (p.1 r).1 = (rep p.1 hσ (σ r)).1

theorem TrOK.near {d m : ℕ} {σ : Fin d → Fin m} {hσ : Function.Surjective σ}
    {p : (Fin d → FLab N) × (Fin m → GLab N)} (h : TrOK hσ p) (kk : Fin m) :
    pdist (p.2 (finRotate m kk)).1 (rep p.1 hσ kk).1.1 ≤ 1 := by
  have h1 := Fintype.mem_piFinset.1 h.1 (finRotate m kk)
  rw [Equiv.symm_apply_apply] at h1
  have h2 := (Finset.mem_product.1 h1).1
  rw [Finset.mem_insert, Finset.mem_singleton] at h2
  exact pdist_end_le _ h2

/-- The length of a trace. -/
def trLen {d m : ℕ} {σ : Fin d → Fin m} (hσ : Function.Surjective σ)
    (p : (Fin d → FLab N) × (Fin m → GLab N)) : ℝ := ∑ kk, (pdist (p.2 kk).1 (rep p.1 hσ kk).1.1 : ℝ)

theorem trLen_nonneg {d m : ℕ} {σ : Fin d → Fin m} (hσ : Function.Surjective σ)
    (p : (Fin d → FLab N) × (Fin m → GLab N)) : 0 ≤ trLen hσ p :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem TrOK.dist {d m : ℕ} {σ : Fin d → Fin m} {hσ : Function.Surjective σ}
    {p : (Fin d → FLab N) × (Fin m → GLab N)} (h : TrOK hσ p) (r : Fin d) (kk : Fin m) :
    (pdist (p.1 r).1.1 (rep p.1 hσ kk).1.1 : ℝ) ≤ 2 * m + 2 * m * trLen hσ p := by
  rw [h.2 r]
  exact chain_le' (fun kk => (rep p.1 hσ kk).1.1) (fun kk => (p.2 kk).1) h.near (σ r) kk

theorem TrOK.vlen_le {d m : ℕ} {σ : Fin d → Fin m} {hσ : Function.Surjective σ}
    {p : (Fin d → FLab N) × (Fin m → GLab N)} (h : TrOK hσ p) :
    vlen p.1 ≤ (d : ℝ) ^ 2 * (2 * m) + (d : ℝ) ^ 2 * (2 * m) * trLen hσ p := by
  unfold vlen
  calc ∑ r, ∑ r', (pdist (p.1 r).1.1 (p.1 r').1.1 : ℝ)
      ≤ ∑ _r : Fin d, ∑ _r' : Fin d, (2 * m + 2 * m * trLen hσ p) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' _ => by
          have := h.dist r (σ r')
          rwa [← h.2 r'] at this
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring

section Term

variable {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

theorem logDetTerm_zero_of_not {d m : ℕ} {σ : Fin d → Fin m} (hσ : Function.Surjective σ)
    (p : (Fin d → FLab N) × (Fin m → GLab N)) (h : ¬ TrOK hσ p) (B : Field ℤ (Lie N)) :
    logDetTerm tg G b (expField B) p.1 σ p.2 = 0 := by
  by_cases h1 : p.2 ∈ traceSet p.1 hσ
  · have h2 : ¬ ∀ r, (p.1 r).1 = (rep p.1 hσ (σ r)).1 := fun h2 => h ⟨h1, h2⟩
    push Not at h2
    obtain ⟨r, hr⟩ := h2
    obtain ⟨r', hr'⟩ : ∃ r', fiberEnum σ (σ r) r' = r := by
      have hm : r ∈ ((Finset.univ.filter fun s => σ s = σ r : Finset (Fin d)) : Set (Fin d)) := by simp
      rw [← Finset.range_orderEmbOfFin _ rfl] at hm
      exact hm
    unfold logDetTerm
    split_ifs
    · refine Finset.prod_eq_zero (Finset.mem_univ (σ r)) ?_
      rw [logDetFactor_eq_sum p.1 hσ]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i.1 = (rep p.1 hσ (σ r)).1 := Finset.mem_singleton.1 (Finset.mem_product.1 hi).1
      rw [gaugeDDerivZ_eq_zero_of_ne _ i _ B (r₀ := r') (by rw [hr', hi']; exact hr), mul_zero]
    · rfl
  · exact logDetTerm_eq_zero p.1 hσ h1 B

variable (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b)) (hG : IsGaugeCondOn coarse tg δ c C G)
  (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ0 : 0 < δ)
include hb htg hG hN hc H hδ0

/-- The product of the factors, at the labels where a trace term can be nonzero. -/
theorem locU_prod {d m : ℕ} (hd : 0 < d) {σ : Fin d → Fin m} (hσ : Function.Surjective σ) (n : ℕ) :
    LocU (fun (p : {p : (Fin d → FLab N) × (Fin m → GLab N) // TrOK hσ p}) B =>
      ∏ kk, logDetFactor tg G b (expField B) p.1.1 σ p.1.2 kk)
      (fun p => (p.1.1 ⟨0, hd⟩).1.1) (fun p => trLen hσ p.1) n := by
  have h1 : LocV (fun (p : {p : (Fin d → FLab N) × (Fin m → GLab N) // TrOK hσ p}) B =>
      ∏ kk, logDetFactor tg G b (expField B) p.1.1 σ p.1.2 kk) (fun p => (p.1.1 ⟨0, hd⟩).1.1)
      (fun p => trLen hσ p.1) (fun p => ∑ kk, (pdist (p.1.1 ⟨0, hd⟩).1.1 (rep p.1.1 hσ kk).1.1 : ℝ)) n :=
    LocV.prod (Finset.univ : Finset (Fin m)) (E := fun (kk : Fin m) (p : {p : (Fin d → FLab N) × (Fin m → GLab N) // TrOK hσ p}) =>
      (pdist (p.1.2 kk).1 (rep p.1.1 hσ kk).1.1 : ℝ))
      (D := fun (kk : Fin m) (p : {p : (Fin d → FLab N) × (Fin m → GLab N) // TrOK hσ p}) =>
        (pdist (p.1.1 ⟨0, hd⟩).1.1 (rep p.1.1 hσ kk).1.1 : ℝ))
      (F := fun (kk : Fin m) (p : {p : (Fin d → FLab N) × (Fin m → GLab N) // TrOK hσ p}) B =>
        logDetFactor tg G b (expField B) p.1.1 σ p.1.2 kk)
      (fun _ _ => Nat.cast_nonneg _) fun kk _ =>
        ((locU_factor hb htg hG hN hc H hδ0 hσ kk n).reindex Subtype.val).toV fun p => (p.1.1 ⟨0, hd⟩).1.1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine h1.toLocU (c₀ := m * (2 * m)) (c₁ := m * (2 * m)) (by positivity) (by positivity)
    (fun p => trLen_nonneg hσ p.1) fun p => ?_
  calc ∑ kk, (pdist (p.1.1 ⟨0, hd⟩).1.1 (rep p.1.1 hσ kk).1.1 : ℝ)
      ≤ ∑ _kk : Fin m, (2 * m + 2 * m * trLen hσ p.1) := Finset.sum_le_sum fun kk _ => p.2.dist _ kk
    _ = m * (2 * m) + m * (2 * m) * trLen hσ p.1 := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- **A trace term**, centred at the first label, with the decay in the length of the labels. -/
theorem locU_term {d m : ℕ} (hd : 0 < d) {σ : Fin d → Fin m} (hσ : Function.Surjective σ) (n : ℕ) :
    LocU (fun (p : (Fin d → FLab N) × (Fin m → GLab N)) B => logDetTerm tg G b (expField B) p.1 σ p.2)
      (fun p => (p.1 ⟨0, hd⟩).1.1) (fun p => vlen p.1) n := by
  refine LocU.of_subtype (P := TrOK hσ) ?_ fun p hp B => logDetTerm_zero_of_not hσ p hp B
  have h3 := (locU_prod hb htg hG hN hc H hδ0 hd hσ n).length (E' := fun p => vlen p.1.1)
    (c₀ := (d : ℝ) ^ 2 * (2 * m)) (c₁ := (d : ℝ) ^ 2 * (2 * m)) (by positivity)
    (fun p => trLen_nonneg hσ p.1) fun p => p.2.vlen_le
  have h4 := h3.smul (f := fun p => if ∀ k, ¬ InCoarseZ b (p.1.2 k).1 then 1 else 0) (M := 1)
    (fun p => by split_ifs <;> simp) zero_le_one fun p => vlen_nonneg _
  refine h4.congr fun p B => ?_
  unfold logDetTerm
  split_ifs
  · rw [one_mul]
  · rw [zero_mul]

omit hb htg hG hN hc H hδ0 in
theorem card_traceSet_le {d m : ℕ} {σ : Fin d → Fin m} (hσ : Function.Surjective σ) (is : Fin d → FLab N) :
    (traceSet is hσ).card ≤ (2 * Fintype.card (LieIdx N)) ^ m := by
  unfold traceSet
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_pow_card _ _ (2 * Fintype.card (LieIdx N)) fun kk _ => ?_).trans (by simp)
  unfold ends
  rw [Finset.card_product, Finset.card_univ]
  exact Nat.mul_le_mul_right _ Finset.card_le_two

/-- The trace of one surjection. -/
theorem locU_trace {d m : ℕ} (hd : 0 < d) {σ : Fin d → Fin m} (hσ : Function.Surjective σ) (n : ℕ) :
    LocU (fun (is : Fin d → FLab N) B => ∑' φs : Fin m → GLab N, logDetTerm tg G b (expField B) is σ φs)
      (fun is => (is ⟨0, hd⟩).1.1) vlen n := by
  have h0 : LocU (fun (q : {q : (Fin d → FLab N) × (Fin m → GLab N) // q.2 ∈ traceSet q.1 hσ}) B =>
      logDetTerm tg G b (expField B) q.1.1 σ q.1.2) (fun q => (q.1.1 ⟨0, hd⟩).1.1) (fun q => vlen q.1.1) n :=
    (locU_term hb htg hG hN hc H hδ0 hd hσ n).reindex Subtype.val
  have h1 : LocU (fun (is : Fin d → FLab N) B => ∑ φs ∈ traceSet is hσ, logDetTerm tg G b (expField B) is σ φs)
      (fun is => (is ⟨0, hd⟩).1.1) vlen n := LocU.sum (card_traceSet_le hσ) h0
  exact h1.congr fun is B => (tsum_eq_sum fun φs hφ => logDetTerm_eq_zero is hσ hφ B).symm

/-- The traces with `m` factors. -/
theorem locU_traces {d : ℕ} (hd : 0 < d) (m n : ℕ) :
    LocU (fun (is : Fin d → FLab N) B => ∑ σ : Fin d → Fin m, if Function.Surjective σ then
      ∑' φs : Fin m → GLab N, logDetTerm tg G b (expField B) is σ φs else 0) (fun is => (is ⟨0, hd⟩).1.1) vlen n := by
  refine LocU.fsum (F := fun (σ : Fin d → Fin m) (is : Fin d → FLab N) (B : Field ℤ (Lie N)) =>
    if Function.Surjective σ then ∑' φs : Fin m → GLab N, logDetTerm tg G b (expField B) is σ φs else 0)
    Finset.univ vlen_nonneg fun σ _ => ?_
  by_cases hσ : Function.Surjective σ
  · simpa only [if_pos hσ] using locU_trace hb htg hG hN hc H hδ0 hd hσ n
  · simpa only [if_neg hσ] using LocU.zero (N := N) (y := fun is : Fin d → FLab N => (is ⟨0, hd⟩).1.1) (E := vlen) (n := n)

/-- **The vertex of `-log|det(𝔨_*𝒟(A))|`.** -/
theorem locU_logDet {d : ℕ} (hd : 0 < d) (n : ℕ) :
    LocU (fun (is : Fin d → FLab N) B => logDetDerivZ tg G b (expField B) is) (fun is => (is ⟨0, hd⟩).1.1) vlen n := by
  unfold logDetDerivZ
  refine LocU.fsum (F := fun (m : Fin (d + 1)) (is : Fin d → FLab N) (B : Field ℤ (Lie N)) =>
    if (m : ℕ) = 0 then (0 : ℝ) else ((-1 : ℝ) ^ (m : ℕ) / (m : ℕ)) * ∑ σ : Fin d → Fin m,
      if Function.Surjective σ then ∑' φs : Fin m → GLab N, logDetTerm tg G b (expField B) is σ φs else 0)
    Finset.univ vlen_nonneg fun m _ => ?_
  by_cases hm : (m : ℕ) = 0
  · simpa only [if_pos hm] using
      LocU.zero (N := N) (y := fun is : Fin d → FLab N => (is ⟨0, hd⟩).1.1) (E := vlen) (n := n)
  · have h := (locU_traces hb htg hG hN hc H hδ0 hd m n).smul (f := fun _ => (-1 : ℝ) ^ (m : ℕ) / (m : ℕ))
      (fun _ => le_rfl) (abs_nonneg _) vlen_nonneg
    simpa only [if_neg hm] using h

/-- **The bounds `VB` of the vertex of `-log|det|`.** -/
theorem vbf_logdet (X : Lie N) (hX : ‖X‖ = 1) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    VBf fun is : Fin d → FLab N => insertCoef (fun U => logDetDerivZ tg G b U is) k (magTildeA1 b X) := by
  obtain ⟨Q, r, hQ, hr, h⟩ := (locU_logDet hb htg hG hN hc H hδ0 hd k).insert_le hb X hX
    (f := fun is U => logDetDerivZ tg G b U is)
  refine ⟨Q, k, r, hQ, hr, fun is => (h is).trans ?_⟩
  have h1 : (pdist (is ⟨0, hd⟩).1.1 0 : ℝ) ≤ vpol is :=
    Finset.single_le_sum (f := fun r => (pdist (is r).1.1 0 : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) k) hQ) (Real.exp_pos _).le

end Term

end YMFlow.M3.Proofs.FieldEnergyS

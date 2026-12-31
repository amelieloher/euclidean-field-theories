module

public import YMFlow.M3.Proofs.FieldEnergyS.Fam
public import YMFlow.M3.Statements.Joint.FieldEnergyS
public import YMFlow.M3.Statements.Frames
public import YMFlow.M2.Statements.Flow
public import YMFlow.Lib.Taylor.Taylor13

/-!
# l.fieldenergy, Part B: the critical family from l.criticalfield, and the gauge data

`exists_family`: for radii `r`, `r'` as in l.criticalfield, a critical family on the tori `Lc m` and on `ℤ⁴` with all the
properties which `CSeq.energy` uses. `GSeq.of`: the data of a gauge condition on the fine tori. `CSeq.graph_ev`: x.vacuumgraphs
along the family, near `V = 1` on every torus, with the radius of the region reduced on each torus.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {ε c₀ : ℝ} {Cj : ℕ → ℝ} {T : Type} {TT : ℕ+ → Type} {K : Construction N ε} {W0 : LocalAction N c₀ Cj}
  {r r' : ℝ} {Lc : ℕ → ℕ+}

theorem GSeq.of {G : GaugeCond N T TT} (hG : IsGaugeCond K.b G) (hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop) :
    ∃ δ c : ℝ, ∃ C : ℕ → ℝ, GSeq K.b G (YMFlow.Lib.Critical.fS K Lc) δ c C ∧ G.tgZ.IsRepOn (InCoarseZ K.b) (InCellB K.b) ∧
      ∀ m, ∀ v : Pt (Torus (YMFlow.Lib.Critical.fS K Lc m)), InCoarseT K.b v →
        ∀ τ, (G.tgT (YMFlow.Lib.Critical.fS K Lc m)).comp ((G.tgT (YMFlow.Lib.Critical.fS K Lc m)).shift v τ) ↔ (G.tgT (YMFlow.Lib.Critical.fS K Lc m)).comp τ := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  have hd : ∀ m, K.b ∣ (YMFlow.Lib.Critical.fS K Lc m : ℕ) := fun m => Dvd.intro _ (YMFlow.Lib.Critical.fS_val K Lc m).symm
  have hok := TgOK.of hb hG hd
  obtain ⟨δ, c, hδ, hc, C, hr, hZ, hT, hconv⟩ := hG
  refine ⟨δ, c, C, ⟨YMFlow.Lib.Critical.hN1 K, YMFlow.Lib.Critical.fS_tendsto K hL, hδ, hc, hok, hZ, fun m => (hT _ (hd m)).2.1, hconv⟩, hr, fun m v hv τ => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, hct, -⟩ := (hT _ (hd m)).1
  exact hct v hv τ

variable {UZ : Field ℤ (SU N) → Field ℤ (SU N)} {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}

/-- **The graphs near the flat field.** -/
theorem CSeq.graph_ev (h : YMFlow.Lib.Critical.CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (H : HaarChart N) (m : ℕ)
    {F2 : Field (Torus (Lc m)) (SU N) → ℝ} {S : Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N) → ℝ}
    (hV : ∃ cv : ℝ, 0 < cv ∧ ∀ c' : ℝ, 0 < c' → c' ≤ cv → ∃ c'' : ℝ, 0 < c'' ∧ ∃ κ : ℝ,
      ∀ V, (∀ f, absSU (V f) ≤ c'') → ∀ U : Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N), IsCriticalT K W0 c' V U → F2 V = S V U + κ) :
    ∃ κ : ℝ, ∀ᶠ B in 𝓝 (0 : Field (Torus (Lc m)) (Lie N)), F2 (expField B) = S (expField B) (UT m (expField B)) + κ := by
  obtain ⟨cv, hcv, hV⟩ := hV
  obtain ⟨c'', hc'', κ, hV⟩ := hV cv hcv le_rfl
  refine ⟨κ, ?_⟩
  have e1 : ∀ᶠ B in 𝓝 (0 : Field (Torus (Lc m)) (Lie N)), ‖B‖ < c'' :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by beta_reduce; rw [norm_zero]; exact hc''))
  filter_upwards [h.near_B m, h.small_ev H m hcv, e1] with B b1 b2 b3
  refine hV _ (fun f => ?_) _ (YMFlow.Lib.Critical.critical_shrink (h.famT m _ b1) b2)
  exact (YMFlow.Lib.SUChart.absSU_expSU_le (YMFlow.Lib.Critical.hN1 K) _).trans ((norm_le_pi_norm _ f).trans b3.le)

end YMFlow.M3.Proofs.FieldEnergyS

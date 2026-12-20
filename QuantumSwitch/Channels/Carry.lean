import QuantumSwitch.Channels.WireMaps

/-!
# Combining independent circuit memories

The identities are channel equalities on arbitrary matrix inputs. They
are used to flatten a known preprocessing, a query block with private
memory, and a known postprocessing into one physical parallel block.
-/

namespace QuantumSwitch.Wires

open QIT Matrix

noncomputable section

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

theorem prod_id_comp (F : Channel B C) (G : Channel A B)
    (R : Type) [Fintype R] [DecidableEq R] :
    (F.comp G).prod (Channel.idChannel R) =
      (F.prod (Channel.idChannel R)).comp (G.prod (Channel.idChannel R)) := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  change MatrixMap.kron (F.map.comp G.map) (Channel.idChannel R).map X =
    MatrixMap.kron F.map (Channel.idChannel R).map
      (MatrixMap.kron G.map (Channel.idChannel R).map X)
  rw [MatrixMap.kron_comp_apply_general]
  simp only [idChannel_map, LinearMap.comp_id]

theorem prod_id_assoc (F : Channel A B) (R S : Type)
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] :
    (F.prod (Channel.idChannel R)).prod (Channel.idChannel S) =
      (Channel.reindex (Equiv.prodAssoc B R S).symm).comp
        ((F.prod (Channel.idChannel (R × S))).comp (Channel.reindex (Equiv.prodAssoc A R S))) := by
  apply channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  rw [Wires.comp_map, Wires.comp_map, reindex_map, reindex_map]
  ext ⟨⟨u,r⟩,s⟩ ⟨⟨v,r'⟩,s'⟩
  rw [prod_id_entry, prod_id_entry]
  change F.map (block (block X s s') r r') u v =
    (F.prod (Channel.idChannel (R × S))).map
      (X.submatrix (Equiv.prodAssoc A R S).symm (Equiv.prodAssoc A R S).symm)
        (u,r,s) (v,r',s')
  rw [prod_id_entry]
  rfl

end

end QuantumSwitch.Wires

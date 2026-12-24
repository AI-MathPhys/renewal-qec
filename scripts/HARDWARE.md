# Hardware input files

Use a short extraction path, such as C:\qec on Windows, or enable long paths. Allow about 6 GB for the extracted hardware supplement, plus space for IBM JSON and Rigetti arrays. The code and processed results ZIP works independently.

Extract both ZIPs into the same new directory. The three files in configs/ and scripts/ shared by the two archives are identical. From the root, after installing the project with the all extra, run

```sh
python -m pip install "h5py>=3.8"
python scripts/fetch_hardware.py --verify-only index.csv ibm_fez.tar.gz ibm_kingston.tar.gz ibm_pittsburgh.tar.gz stability_8_with_resets_raw_data.h5 stability_8_without_resets_raw_data.h5
python scripts/convert_rigetti.py
python scripts/rebuild_ibm_index.py
mkdir -p data/raw_external/ibm_20768087
for dev in fez kingston pittsburgh; do
  tar -xzf "data/downloads/ibm_${dev}.tar.gz" -C data/raw_external/ibm_20768087
done
python experiments/ibm_transfer.py index.csv
python experiments/18_rigetti_reset_intervention.py --soft-shots 20000 --workers 4 --out reproduced_reset.json
```

The Rigetti converter preserves the original shot order, interleaving each qubit's columns according to the recorded measurement schedule. Experiment 18 selects 11 of the 18 circuits. The IBM helper reconstructs the CRLF index from the job metadata and checks it against the [original snapshot](https://github.com/Samuelstein1224/calibration-conditioned-decoding/blob/bbabf3158735d1a91f51a5573a34889446dcb0f7/experiment_data/index.csv). The packaged copy can also be used directly at data/downloads/index.csv. See experiments/ibm_transfer.md for the decoder and job-level analysis.

Google detector records, circuits, logical observations and decoder inputs are already in the paths read by experiments 09, 12, 14, 15, 17, 19, 23 and 24. Keep the eight dynamic-circuit directories isolated. Several drivers enumerate all circuits present, so extracting the entire provider archive into that tree changes the sample. The repetition-code analysis reads the first 8,192 shots of Z samples 00 and 01. File order alone does not establish acquisition chronology.

## Sources and attribution

[hardware_inputs.json](../configs/hardware_inputs.json) lists titles, creators, licenses, source URLs, original sizes and checksums. The data providers distribute these records under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Cite the providers when reusing the data.

- Google Quantum AI [Willow and repetition memory](https://zenodo.org/records/13273331), [dynamic circuits](https://zenodo.org/records/14238907), [RL control](https://zenodo.org/records/18896801) and [stability and memory](https://zenodo.org/records/24142014). [google_members.json](../configs/google_members.json) lists 236 unmodified files selected from five ZIPs, including original internal paths, ZIP CRCs and SHA-256 digests. The parent directories follow the experiment layout.
- [Stein, IBM](https://zenodo.org/records/20768087). Three unchanged tarballs plus a derived job index.
- [Caune et al., Rigetti](https://zenodo.org/records/15364358). Two unchanged HDF5 files for the eight-qubit protocol.

## Rebuild from providers

Run `python scripts/fetch_hardware.py` to list files and sizes. Pass exact filenames to download and verify only those files into data/downloads. The complete set of upstream files needed to rebuild the subset is about 116 GiB. To regenerate the hardware ZIP from these downloads, run `python scripts/package_hardware.py renewal-qec-hardware-v2.0.0.zip`. With an existing extracted Google subset, pass `--selected data` to avoid downloading five large parent ZIPs. The default output of rebuild_ibm_index.py is index.csv at the project root. Use `--out data/downloads/index.csv` to regenerate the archive input instead. To verify an existing ZIP, pass `--verify-only`.
